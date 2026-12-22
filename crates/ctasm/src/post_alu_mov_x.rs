//! `post_x`'s AluMov group (ALU, MOV, MOVSX/MOVZX, LEA, XCHG), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
use crate::elf::Image;
use crate::isa::*;
use crate::post_x::{clear_cmp_x, one_x};
use crate::post_xm::*;
use crate::post_xv::*;
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::{eq_gpr, eq_opnd};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::post_x::{post_body, succ_v};
#[cfg(verus_keep_ghost)]
use crate::sound::{grp, Grp};
use vstd::prelude::*;

verus! {

/// Lanes of the constant `c` that are not zero (`nz8`).
fn nz8_x(c: i128) -> (r: u8)
    requires 0 <= c,
    ensures r == nz8(c as int),
{
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        assert(pow2_8(0) == 1 && pow2_8(1) == 0x100 && pow2_8(2) == 0x1_0000 && pow2_8(3) == 0x100_0000);
        assert(pow2_8(4) == 0x1_0000_0000 && pow2_8(5) == 0x100_0000_0000 && pow2_8(6) == 0x1_0000_0000_0000);
        assert(pow2_8(7) == 0x100_0000_0000_0000);
        assert(c / 1 == c);
    }
    mk8_x(
        c % 256 != 0, (c / 0x100) % 256 != 0, (c / 0x1_0000) % 256 != 0, (c / 0x100_0000) % 256 != 0,
        (c / 0x1_0000_0000) % 256 != 0, (c / 0x100_0000_0000) % 256 != 0, (c / 0x1_0000_0000_0000) % 256 != 0,
        (c / 0x100_0000_0000_0000) % 256 != 0,
    )
}

fn known_x(v: AbsVal) -> (r: bool)
    ensures r == known(v),
{
    v.sec == 0 && matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.lo == v.range.hi
}

fn uhi_x(w: Width, v: AbsVal) -> (r: i128)
    requires w != Width::W16, vok(v),
    ensures r == uhi(w, v), r < two64(),
{
    if matches!(v.kind, Kind::Num) && 0 <= v.range.lo { v.range.hi } else { wmod_x(w) - 1 }
}

/// `simm`.
fn simm_x(w: Width, src: Opnd, v: AbsVal) -> (r: AbsVal)
    requires vok(v),
    ensures r == simm(w, src, v), vok(r),
{
    match src {
        Opnd::Imm(i) => if is_w8(w) && i < 0 { AbsVal { sec: 0, kind: Kind::Num, range: Range { lo: i as i128, hi: i as i128, lt: None } } } else { v },
        _ => v,
    }
}

fn and_val_x(w: Width, p: AbsVal, q: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(p), vok(q),
    ensures r == and_val(w, p, q), vok(r),
{
    let sec = if known_x(q) { p.sec & nz8_x(q.range.lo) } else if known_x(p) { q.sec & nz8_x(p.range.lo) } else { p.sec | q.sec };
    let (hp, hq) = (uhi_x(w, p), uhi_x(w, q));
    let hi: i128 = if hp < hq { hp } else { hq };
    AbsVal { sec: sec & wmask_x(w), kind: Kind::Num, range: num_w_x(w, 0, hi, None) }
}

fn num_x(sec: u8, range: Range) -> (r: AbsVal)
    requires range.lo <= range.hi, 0 <= range.lo, range.hi < two64(),
    ensures r == num(sec, range), vok(r),
{
    AbsVal { sec, kind: Kind::Num, range }
}

/// `smear`.
fn smear_x(n: u64) -> (r: u64)
    ensures r == smear(n),
{
    let a = n | (n >> 1u64);
    let b = a | (a >> 2u64);
    let c = b | (b >> 4u64);
    let d = c | (c >> 8u64);
    let e = d | (d >> 16u64);
    e | (e >> 32u64)
}

/// `xor_hi`.
fn xor_hi_x(w: Width, p: AbsVal, q: AbsVal) -> (r: i128)
    requires w != Width::W16, vok(p), vok(q),
    ensures r == xor_hi(w, p, q), 0 <= r,
{
    let (hp, hq) = (uhi_x(w, p), uhi_x(w, q));
    let n: i128 = if hp < hq { hq } else { hp };
    if 0 <= n && n < wmod_x(w) && (smear_x(n as u64) as i128) < wmod_x(w) { smear_x(n as u64) as i128 } else { wmod_x(w) - 1 }
}

/// `alu_abs`.
fn alu_abs_x(op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool) -> (r: AbsVal)
    requires w != Width::W16, vok(p), vok(q),
    ensures r == alu_abs(op, w, p, q, csec, same), vok(r),
{
    match op {
        Alu::Add => add_val_x(w, p, q),
        Alu::Sub | Alu::Cmp => if same { cst_x(w, 0) } else { sub_val_x(w, p, q) },
        Alu::Xor => if same { cst_x(w, 0) } else { num_x((p.sec | q.sec) & wmask_x(w), num_w_x(w, 0, xor_hi_x(w, p, q), None)) },
        Alu::And | Alu::Test => and_val_x(w, p, q),
        Alu::Or => num_x((p.sec | q.sec) & wmask_x(w), full_w_x(w)),
        Alu::Adc | Alu::Sbb => num_x(pfx8_x(p.sec | q.sec | (if csec { 1u8 } else { 0u8 })) & wmask_x(w), full_w_x(w)),
    }
}

/// `fl_arith`.
fn fl_arith_x(all: bool, lo: bool) -> (r: Vec<FlagT>)
    ensures r@ == fl_arith(all, lo),
{
    fl6_x(ft_x(all), ft_x(lo), ft_x(lo), ft_x(all), ft_x(all), ft_x(all))
}

/// `alu_fl`.
fn alu_fl_x(op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool, r: AbsVal) -> (f: Vec<FlagT>)
    requires w != Width::W16,
    ensures f@ == alu_fl(op, w, p, q, csec, same, r),
{
    match op {
        Alu::And | Alu::Or | Alu::Xor | Alu::Test => fl6_x(
            FlagT::Pub, ft_x(bit8_x(r.sec, 0)), FlagT::Undef, ft_x(r.sec & wmask_x(w) != 0),
            ft_x(bit8_x(r.sec, (wb_x(w) - 1) as u8)), FlagT::Pub,
        ),
        _ => if same && (matches!(op, Alu::Sub) || matches!(op, Alu::Cmp)) {
            fl_arith_x(false, false)
        } else {
            fl_arith_x((p.sec | q.sec) & wmask_x(w) != 0 || csec, bit8_x(p.sec, 0) || bit8_x(q.sec, 0) || csec)
        },
    }
}

/// `fact`.
fn fact_x(op: Alu, w: Width, dst: Opnd, src: Opnd) -> (r: Option<CmpFact>)
    ensures r == fact(op, w, dst, src),
{
    match (op, dst, src) {
        (Alu::Cmp, Opnd::Reg(x), Opnd::Reg(_)) | (Alu::Cmp, Opnd::Reg(x), Opnd::Imm(_)) => Some(CmpFact::Cmp { w, a: x, b: src }),
        (Alu::Test, Opnd::Reg(x), Opnd::Reg(y)) => if eq_gpr(x, y) { Some(CmpFact::Test { w, a: x }) } else { None },
        _ => None,
    }
}

/// `post_alu`.
/// `post_alu`'s value and its state before the write (split from `alu_x` for its rlimit).
fn alu_mid_x(a: AbsState, op: Alu, w: Width, dst: Opnd, src: Opnd, p: AbsVal, q: AbsVal, csec: bool) -> (r: (AbsState, AbsVal))
    requires wf(a@), ranges_ok(a@), w != Width::W16, vok(p), vok(q),
    ensures ({
        let same = dst is Reg && dst == src;
        &&& r.1 == alu_abs(op, w, p, q, csec, same) && vok(r.1)
        &&& r.0@ == (AbsSt { flags: alu_fl(op, w, p, q, csec, same, r.1), cmp: fact(op, w, dst, src), ..a@ })
        &&& wf(r.0@) && ranges_ok(r.0@)
    }),
{
    let same = matches!(dst, Opnd::Reg(_)) && eq_opnd(dst, src);
    let r = alu_abs_x(op, w, p, q, csec, same);
    let f = alu_fl_x(op, w, p, q, csec, same, r);
    let fc = fact_x(op, w, dst, src);
    let mut a1 = a;
    with_flags_x(&mut a1, f);
    a1.cmp = fc;
    proof { assert(a1@ =~= (AbsSt { flags: alu_fl(op, w, p, q, csec, same, r), cmp: fact(op, w, dst, src), ..a@ })); }
    (a1, r)
}

fn alu_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: Alu, w: Width, dst: Opnd, src: Opnd, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures
        opt_st(r) == post_alu(env(*img, *seed, depth as nat), a@, op, w, dst, src, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    proof { reveal(post_alu); }
    let p = match rd_x(img, seed, depth, &a, dst, w, next) { Some(p) => p, None => return None };
    let q = match rd_x(img, seed, depth, &a, src, w, next) { Some(q) => q, None => return None };
    proof { if w == Width::W16 { assert(false); } }
    let carry = matches!(op, Alu::Adc | Alu::Sbb);
    if carry && matches!(a.flags[0], FlagT::Undef) {
        return None;
    }
    let csec = carry && matches!(a.flags[0], FlagT::Sec);
    let same = matches!(dst, Opnd::Reg(_)) && eq_opnd(dst, src);
    let v = if matches!(op, Alu::Add) && matches!(w, Width::W8)
        && ((is_mptr_x(p) && is_len_x(q)) || (is_len_x(p) && is_mptr_x(q))) {
        let (p2, q2) = (nvw_x(&a.lens, p, Width::W8), nvw_x(&a.lens, q, Width::W8));
        alu_abs_x(op, w, p2, q2, csec, same)
    } else {
        alu_abs_x(op, w, p, q, csec, same)
    };
    let (a1, r) = alu_mid_x(a, op, w, dst, src, p, q, csec);
    if matches!(op, Alu::Cmp | Alu::Test) {
        Some(a1)
    } else {
        wr_x(img, seed, depth, a1, dst, w, v, next)
    }
}

/// `sext`.
fn sext_x(w: Width, v: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(v),
    ensures r == sext(w, v), vok(r),
{
    let sec = v.sec | (if bit8_x(v.sec, (wb_x(w) - 1) as u8) { !wmask_x(w) } else { 0 });
    let range = if matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi < half_x(w) { v.range } else { full_w_x(Width::W8) };
    AbsVal { sec, kind: Kind::Num, range }
}

fn movx_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, signed: bool, w: Width, src_w: Width, dst: Gpr, src: Opnd, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures
        opt_st(r) == (match rd(env(*img, *seed, depth as nat), a@, src, src_w, next) {
            Some(v) => wr(env(*img, *seed, depth as nat), a@, Opnd::Reg(dst), w, if signed { sext(src_w, v) } else { v }, next),
            None => None,
        }),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    let v = match rd_x(img, seed, depth, &a, src, src_w, next) { Some(v) => v, None => return None };
    proof { if src_w == Width::W16 { assert(false); } }
    let v2 = if signed { sext_x(src_w, v) } else { v };
    wr_x(img, seed, depth, a, Opnd::Reg(dst), w, v2, next)
}

fn xchg_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, w: Width, x: Opnd, b: Gpr, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures
        opt_st(r) == (match (rd(env(*img, *seed, depth as nat), a@, x, w, next), rd(env(*img, *seed, depth as nat), a@, Opnd::Reg(b), w, next)) {
            (Some(vx), Some(vb)) => match wr(env(*img, *seed, depth as nat), a@, x, w, vb, next) {
                Some(a1) => wr(env(*img, *seed, depth as nat), a1, Opnd::Reg(b), w, vx, next),
                None => None,
            },
            _ => None,
        }),
        r matches Some(b2) ==> wf(b2@) && ranges_ok(b2@),
{
    let vx = match rd_x(img, seed, depth, &a, x, w, next) { Some(v) => v, None => return None };
    let vb = match rd_x(img, seed, depth, &a, Opnd::Reg(b), w, next) { Some(v) => v, None => return None };
    match wr_x(img, seed, depth, a, x, w, vb, next) {
        Some(a1) => wr_x(img, seed, depth, a1, Opnd::Reg(b), w, vx, next),
        None => None,
    }
}

/// ALU, MOV, MOVSX/MOVZX, LEA and XCHG: `post_data` on `a` with the flags' origin cleared (`post_body`'s data arm),
/// one successor at `next` (`one_x`).
pub fn post_alu_mov_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::AluMov, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    let a0 = clear_cmp_x(a);
    let res = match i {
        Instr::Alu { op, w, dst, src } => alu_x(img, seed, depth, a0, op, w, dst, src, next),
        Instr::Mov { w, dst, src } => match rd_x(img, seed, depth, &a0, src, w, next) {
            Some(v) => wr_x(img, seed, depth, a0, dst, w, simm_x(w, src, v), next),
            None => None,
        },
        Instr::Movx { signed, w, src_w, dst, src } => movx_x(img, seed, depth, a0, signed, w, src_w, dst, src, next),
        Instr::Lea { w, dst, m } => {
            if matches!(w, Width::W16) { None } else {
                let v = abs_ea_x(&a0, m, next);
                wr_x(img, seed, depth, a0, Opnd::Reg(dst), w, v, next)
            }
        },
        Instr::Xchg { w, a: x, b } => xchg_x(img, seed, depth, a0, w, x, b, next),
        _ => { proof { assert(false); } None },
    };
    one_x(next, res)
}

} // verus!
