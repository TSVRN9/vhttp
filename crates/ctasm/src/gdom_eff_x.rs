//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G2): the exec premise builders of the frame, exact effects and
//! remainders (`p_frame`, `p_xfer`, `p_rem`). `None` rejects the edge: a state without 16 registers, an ill-formed
//! one, or a `pc + n` past 2^64.
use crate::elf::Image;
use crate::gdom::*;
use crate::infer_call::{gx, wf_x};
use crate::judge_mem::Env;
use crate::isa::*;
use crate::post_x::ranges_ok_x;
use crate::rel::Var;
use crate::rel_alu::{aff_x, alu_cls_x, ex_x, exr_x, p2s_x, shr_t_x, uv_x, wd_x, Aff};
use crate::rel_keep::{kcls_x, kill_k_x, st_acc_k_x};
use crate::rel_mem::{eq_mem_x, kill_x, mem_cls_x, reload_x, st_acc_x};
use crate::rel_x::{compat_x, eq_var, var_av_x};
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::{eq_kind, eq_sym, eq_width};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{aff, alu_cls, ex, exr, gi, shr_t, wd};
#[cfg(verus_keep_ghost)]
use crate::rel_keep::{kcls, kill_keep, st_acc_k};
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{eq_mem, keep_v, kill_mem, mem_cls, st_acc};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::uv;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_strictly_increases, lemma_pow2_unfold, pow2};
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::andm;

verus! {

// ---- term lists ----

pub open spec fn lfs(v: Seq<LFX>) -> Seq<LF<EV>> { v.map_values(|f: LFX| f@) }

pub open spec fn lcs(v: Seq<LCX>) -> Seq<LC<EV>> { v.map_values(|c: LCX| c@) }

fn push_f(v: &mut Vec<LFX>, f: LFX)
    ensures lfs(final(v)@) == lfs(old(v)@).push(f@),
{
    let ghost g = f@;
    v.push(f);
    proof { assert(lfs(v@) =~= lfs(old(v)@).push(g)); }
}

fn push_c(v: &mut Vec<LCX>, c: LCX)
    ensures lcs(final(v)@) == lcs(old(v)@).push(c@),
{
    let ghost g = c@;
    v.push(c);
    proof { assert(lcs(v@) =~= lcs(old(v)@).push(g)); }
}

fn one_x(p: EV, x: i128) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == seq![(p, x as int)],
{
    let mut r = Vec::with_capacity(1);
    r.push((p, x));
    proof { assert(etsv(r@) =~= seq![(p, x as int)]); }
    r
}

fn two_x(p: EV, x: i128, q: EV, y: i128) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == seq![(p, x as int), (q, y as int)],
{
    let mut r = Vec::with_capacity(2);
    r.push((p, x));
    r.push((q, y));
    proof { assert(etsv(r@) =~= seq![(p, x as int), (q, y as int)]); }
    r
}

/// `d2(p, q)`.
fn d2_x(p: EV, q: EV) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == d2(p, q),
{
    two_x(p, 1, q, -1)
}

/// `aff_eq(d, x)`'s terms.
fn aff_ts_x(d: Gpr, x: Aff) -> (r: Vec<(EV, i128)>)
    ensures etsv(r@) == aff_eq(d, x).ts,
{
    let mut r = Vec::with_capacity(3);
    r.push((EV::Post(Var::G(d)), 1i128));
    r.push((EV::Pre(Var::G(x.y)), -(x.sy as i128)));
    r.push((EV::Pre(Var::G(x.z)), -(x.sz as i128)));
    proof { assert(etsv(r@) =~= aff_eq(d, x).ts); }
    r
}

fn aff_eq_x(d: Gpr, x: Aff) -> (r: LFX)
    requires x.c > i128::MIN,
    ensures r@ == aff_eq(d, x),
{
    LFX { ts: aff_ts_x(d, x), c: -x.c }
}

fn eq_av_x(x: AbsVal, y: AbsVal) -> (r: bool)
    ensures r == (x == y),
{
    let lt = match (x.range.lt, y.range.lt) {
        (Some((s1, c1)), Some((s2, c2))) => eq_sym(s1, s2) && c1 == c2,
        (None, None) => true,
        _ => false,
    };
    x.sec == y.sec && eq_kind(x.kind, y.kind) && x.range.lo == y.range.lo && x.range.hi == y.range.hi && lt
}

// ---- L9: remainders, quotients, wrap ----

/// `andm`'s condition on `q`.
pub open spec fn andm_p(w: Width, k: i64, q: nat) -> bool {
    1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1
}

/// `andm(i)`, with `2^q`.
fn andm_x(i: Instr) -> (r: Option<(Gpr, u8, i128)>)
    ensures
        r matches Some((d, q, p)) ==> andm(i) == Some((d, q as nat)) && p as int == pow2(q as nat) && q <= 62,
        r is None ==> andm(i) is None,
{
    match i {
        Instr::Alu { op: Alu::And, w, dst: Opnd::Reg(d), src: Opnd::Imm(k) } => {
            let top: u8 = if eq_width(w, Width::W8) { 62 } else if eq_width(w, Width::W4) { 31 } else { 0 };
            let mut q: u8 = 1;
            let mut p: i128 = 2;
            proof { lemma2_to64(); }
            while q <= top
                invariant
                    i == (Instr::Alu { op: Alu::And, w, dst: Opnd::Reg(d), src: Opnd::Imm(k) }),
                    1 <= q <= top + 1, top <= 62, p as int == pow2(q as nat),
                    top == (if w == Width::W8 { 62u8 } else if w == Width::W4 { 31u8 } else { 0u8 }),
                    forall|q2: nat| 1 <= q2 < q ==> !(#[trigger] andm_p(w, k, q2)),
                decreases top + 1 - q,
            {
                if k as i128 == p - 1 {
                    proof {
                        let qn = q as nat;
                        assert(andm_p(w, k, qn));
                        assert(exists|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1);
                        assert(andm(i) is Some);
                        let q2 = andm(i)->Some_0.1;
                        assert(andm_p(w, k, q2));
                        if q2 < q as nat { lemma_pow2_strictly_increases(q2, q as nat); }
                        if q2 > q as nat { lemma_pow2_strictly_increases(q as nat, q2); }
                    }
                    return Some((d, q, p));
                }
                proof {
                    lemma2_to64();
                    vstd::arithmetic::power2::lemma2_to64_rest();
                    lemma_pow2_unfold((q + 1) as nat);
                    lemma_pow2_strictly_increases(q as nat, 63);
                    assert(p < 0x8000_0000_0000_0000i128);
                }
                p = p * 2;
                q = q + 1;
            }
            proof {
                if exists|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1 {
                    let q2 = choose|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1;
                    assert(andm_p(w, k, q2));
                }
            }
            None
        },
        _ => None,
    }
}

/// `p_rem`'s `and` part.
pub open spec fn rem1(i: Instr, a: AbsSt, b: AbsSt) -> (Seq<LF<EV>>, Seq<LC<EV>>) {
    match andm(i) {
        Some((d, q)) => if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) {
            let x = d2(EV::Post(Var::G(d)), EV::Pre(Var::G(d)));
            (seq![LF { ts: x, c: 0 }, LF { ts: seq![(EV::Post(Var::G(d)), 1int)], c: -(pow2(q) - 1) }], seq![LC { ts: x, t: q, r: 0 }])
        } else {
            (seq![], seq![])
        },
        None => (seq![], seq![]),
    }
}

/// `p_rem`'s `shr` part.
pub open spec fn rem2(i: Instr, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match (shr_t(i), wd(i)) {
        (Some(t), Some(d)) => if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) {
            let m = pow2(t as nat) as int;
            let x = seq![(EV::Post(Var::G(d)), m), (EV::Pre(Var::G(d)), -1int)];
            seq![LF { ts: x, c: 0 }, LF { ts: sc(x, -1), c: -(m - 1) }]
        } else {
            seq![]
        },
        _ => seq![],
    }
}

fn rem1_x(i: Instr, a: &AbsState, b: &AbsState, pi: &mut Vec<LFX>, pc: &mut Vec<LCX>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16, old(pi)@.len() == 0, old(pc)@.len() == 0,
    ensures lfs(final(pi)@) == rem1(i, a@, b@).0, lcs(final(pc)@) == rem1(i, a@, b@).1,
{
    if let Some((d, q, p)) = andm_x(i) {
        if uv_x(a.gpr[gx(d)]) && uv_x(b.gpr[gx(d)]) {
            push_f(pi, LFX { ts: d2_x(EV::Post(Var::G(d)), EV::Pre(Var::G(d))), c: 0 });
            push_f(pi, LFX { ts: one_x(EV::Post(Var::G(d)), 1), c: -(p - 1) });
            push_c(pc, LCX { ts: d2_x(EV::Post(Var::G(d)), EV::Pre(Var::G(d))), t: q, r: 0 });
            proof { assert(lfs(pi@) =~= rem1(i, a@, b@).0); assert(lcs(pc@) =~= rem1(i, a@, b@).1); }
            return;
        }
    }
    proof { assert(lfs(pi@) =~= rem1(i, a@, b@).0); assert(lcs(pc@) =~= rem1(i, a@, b@).1); }
}

fn rem2_x(i: Instr, a: &AbsState, b: &AbsState, pi: &mut Vec<LFX>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures lfs(final(pi)@) == lfs(old(pi)@) + rem2(i, a@, b@),
{
    if let (Some(t), Some(d)) = (shr_t_x(i), wd_x(i)) {
        if uv_x(a.gpr[gx(d)]) && uv_x(b.gpr[gx(d)]) {
            let m = p2s_x(t) as i128;
            push_f(pi, LFX { ts: two_x(EV::Post(Var::G(d)), m, EV::Pre(Var::G(d)), -1), c: 0 });
            push_f(pi, LFX { ts: two_x(EV::Post(Var::G(d)), -m, EV::Pre(Var::G(d)), 1), c: -(m - 1) });
            proof {
                let x = seq![(EV::Post(Var::G(d)), m as int), (EV::Pre(Var::G(d)), -1int)];
                assert(sc(x, -1) =~= seq![(EV::Post(Var::G(d)), (-m) as int), (EV::Pre(Var::G(d)), 1int)]);
                assert(lfs(pi@) =~= lfs(old(pi)@) + rem2(i, a@, b@));
            }
            return;
        }
    }
    proof { assert(lfs(pi@) =~= lfs(old(pi)@) + rem2(i, a@, b@)); }
}

/// `kpt`.
fn kpt_x(v: AbsVal) -> (r: bool)
    ensures r == kpt(v),
{
    eq_kind(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.lo == v.range.hi && v.range.hi <= 0xffff_ffff_ffff_ffff
}

/// `low32`: of `k + 2^64`, which is not negative.
fn low32_x(k: i64) -> (r: u64)
    ensures r == low32(k),
{
    let z: i128 = k as i128 + 0x1_0000_0000i128 * 0x1_0000_0000i128;
    proof { vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(0x1_0000_0000int, k as int, 0x1_0000_0000int); }
    (z % 0x1_0000_0000) as u64
}

/// `andk`.
fn andk_x(i: Instr, a: &AbsState) -> (r: Option<(Gpr, Gpr, u64)>)
    requires a.gpr@.len() == 16,
    ensures r == andk(i, a@),
{
    match i {
        Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(y) } =>
            if kpt_x(a.gpr[gx(y)]) && !(kpt_x(a.gpr[gx(d)]) && a.gpr[gx(d)].range.lo > a.gpr[gx(y)].range.lo) { Some((d, d, a.gpr[gx(y)].range.lo as u64)) }
            else if kpt_x(a.gpr[gx(d)]) { Some((d, y, a.gpr[gx(d)].range.lo as u64)) }
            else { None },
        Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } =>
            if k < 0 { Some((d, d, (k as i128 + 0x1_0000_0000_0000_0000) as u64)) } else { None },
        Instr::Alu { op: Alu::And, w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Imm(k) } =>
            if andm_x(i).is_none() { Some((d, d, low32_x(k))) } else { None },
        Instr::Mov { w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Reg(y) } => Some((d, y, 0xffff_ffff)),
        _ => None,
    }
}

/// `tzc(m, 63)` and `2^tzc(m, 63)`.
fn tzc_x(m: u64) -> (r: (u8, u64))
    ensures r.0 as nat == tzc(m, 63), r.0 <= 63, r.1 as nat == pow2(r.0 as nat),
{
    let mut x = m;
    let mut t: u8 = 0;
    let mut p: u64 = 1;
    proof { lemma2_to64(); }
    while t < 63 && x != 0 && x % 2 == 0
        invariant t <= 63, t + tzc(x, (63 - t) as nat) == tzc(m, 63), p as nat == pow2(t as nat),
        decreases 63 - t,
    {
        proof {
            lemma_pow2_unfold((t + 1) as nat);
            lemma_pow2_strictly_increases(t as nat, 63);
            vstd::arithmetic::power2::lemma2_to64_rest();
        }
        x = x / 2;
        t = t + 1;
        p = p * 2;
    }
    (t, p)
}

/// `mcov(m, t, hi)` for `p == 2^t`.
fn mcov_x(m: u64, t: u8, p: u64, hi: i128) -> (r: bool)
    requires t <= 63, p as nat == pow2(t as nat),
    ensures r == mcov(m, t as nat, hi as int),
{
    proof { vstd::arithmetic::power2::lemma_pow2_pos(t as nat); }
    let mm = m | (p - 1);
    hi <= mm as i128 && (mm >> 1u64) & !mm == 0u64
}

/// `p_rem`'s AND-EFF part appended.
fn rem_and_x(i: Instr, a: &AbsState, b: &AbsState, pi: &mut Vec<LFX>, pc: &mut Vec<LCX>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures
        lfs(final(pi)@) == lfs(old(pi)@) + rem_and(i, a@, b@).0,
        lcs(final(pc)@) == lcs(old(pc)@) + rem_and(i, a@, b@).1,
{
    if let Some((d, x, m)) = andk_x(i, a) {
        if crate::rel_ref::uvl_x(a.gpr[gx(x)]) && uv_x(b.gpr[gx(d)]) {
            push_f(pi, LFX { ts: d2_x(EV::Post(Var::G(d)), EV::Pre(Var::G(x))), c: 0 });
            let (t, p) = tzc_x(m);
            proof { vstd::arithmetic::power2::lemma_pow2_pos(t as nat); }
            if uv_x(a.gpr[gx(x)]) && mcov_x(m, t, p, a.gpr[gx(x)].range.hi) {
                push_f(pi, LFX { ts: d2_x(EV::Pre(Var::G(x)), EV::Post(Var::G(d))), c: -((p - 1) as i128) });
            }
            if t >= 1 { push_c(pc, LCX { ts: one_x(EV::Post(Var::G(d)), 1), t, r: 0 }); }
            proof { assert(lfs(pi@) =~= lfs(old(pi)@) + rem_and(i, a@, b@).0); assert(lcs(pc@) =~= lcs(old(pc)@) + rem_and(i, a@, b@).1); }
            return;
        }
    }
    proof { assert(lfs(pi@) =~= lfs(old(pi)@) + rem_and(i, a@, b@).0); assert(lcs(pc@) =~= lcs(old(pc)@) + rem_and(i, a@, b@).1); }
}

pub fn mrep_x(v: AbsVal) -> (r: bool)
    ensures r == mrep(v),
{
    matches!(v.kind, Kind::Num | Kind::Ptr(Region::Len(_)))
}

fn kind_same(x: Kind, y: Kind) -> (r: bool)
    ensures r == (x is Ptr && x == y),
{
    match (x, y) { (Kind::Ptr(p), Kind::Ptr(q)) => crate::taint_ops::eq_region(p, q), _ => false }
}

/// `wbal`.
fn wbal_x(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> (r: bool)
    ensures r == wbal(vd, x, vy, vz),
{
    let (md, my, mz) = (mrep_x(vd), mrep_x(vy), mrep_x(vz));
    let (pd, py) = (matches!(vd.kind, Kind::Ptr(_)), matches!(vy.kind, Kind::Ptr(_)));
    (md && my && mz)
        || (pd && !md && kind_same(vy.kind, vd.kind) && x.sy == 1 && (x.sz == 0 || mz))
        || (pd && !md && kind_same(vz.kind, vd.kind) && x.sz == 1 && (x.sy == 0 || my))
        || (md && py && !my && kind_same(vz.kind, vy.kind) && x.sy as i128 + x.sz as i128 == 0)
}

/// `wrap_cong`.
fn wrap_cong_x(i: Instr, a: &AbsState, b: &AbsState, pc: &mut Vec<LCX>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures lcs(final(pc)@) == lcs(old(pc)@) + wrap_cong(i, a@, b@),
{
    if let (Some(d), Some(x)) = (wd_x(i), aff_x(i)) {
        if wbal_x(b.gpr[gx(d)], x, a.gpr[gx(x.y)], a.gpr[gx(x.z)]) {
            push_c(pc, LCX { ts: aff_ts_x(d, x), t: 64, r: x.c });
            proof { assert(lcs(pc@) =~= lcs(old(pc)@) + wrap_cong(i, a@, b@)); }
            return;
        }
    }
    proof { assert(lcs(pc@) =~= lcs(old(pc)@) + wrap_cong(i, a@, b@)); }
}

pub fn p_rem_x(i: Instr, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_rem(i, a@, b@),
{
    if a.gpr.len() != 16 || b.gpr.len() != 16 {
        return None;
    }
    let mut pi: Vec<LFX> = Vec::new();
    let mut pc: Vec<LCX> = Vec::new();
    rem1_x(i, a, b, &mut pi, &mut pc);
    rem2_x(i, a, b, &mut pi);
    wrap_cong_x(i, a, b, &mut pc);
    rem_and_x(i, a, b, &mut pi, &mut pc);
    let r = PremX { pi, pe: Vec::new(), pc };
    proof {
        let p = p_rem(i, a@, b@);
        assert(p.pi == rem1(i, a@, b@).0 + rem2(i, a@, b@) + rem_and(i, a@, b@).0);
        assert(p.pc == rem1(i, a@, b@).1 + wrap_cong(i, a@, b@) + rem_and(i, a@, b@).1);
        assert(r@.pe =~= p.pe);
    }
    Some(r)
}

// ---- L5: exact effects ----

/// `p_xfer`'s three parts.
pub open spec fn xf1(i: Instr, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match (wd(i), aff(i)) {
        (Some(d), Some(x)) => if ex(a, b, d, x) || exr(a, b, d, x) { seq![aff_eq(d, x)] } else { seq![] },
        _ => seq![],
    }
}

pub open spec fn xf2(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match eq_mem(e, i, (pc + n) as u64, a) {
        Some((d, x)) => if crate::rel::var_av(b.gpr, b.stk, d) == crate::rel::var_av(a.gpr, a.stk, x) { seq![eq0(d2(EV::Post(d), EV::Pre(x)), 0)] } else { seq![] },
        None => seq![],
    }
}

pub open spec fn xf3(i: Instr, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match i {
        Instr::RepMovs { w } => rep_eq(a, b, Gpr::Rdi, w) + rep_eq(a, b, Gpr::Rsi, w),
        Instr::RepStos { w } => rep_eq(a, b, Gpr::Rdi, w),
        _ => seq![],
    }
}

/// `slot_sum` appended.
fn slot_sum_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState, b: &AbsState, pe: &mut Vec<LFX>)
    requires crate::taint_ops::wf(a@), crate::post_xm::ranges_ok(a@), b.gpr@.len() == 16,
    ensures lfs(final(pe)@) == lfs(old(pe)@) + slot_sum(env(*img, *seed, depth as nat), i, next, a@, b@),
{
    let ghost e = env(*img, *seed, depth as nat);
    if let Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) } = i {
        if matches!(op, Alu::Add) || matches!(op, Alu::Sub) {
            let sz: i64 = if matches!(op, Alu::Add) { 1 } else { -1 };
            if let Some((g, Var::S(o))) = reload_x(img, seed, depth, a, m, next, d) {
                if let Some(v) = crate::taint_ops::slot_at_x(&a.stk, o) {
                    let x = Aff { y: d, sy: 1, z: d, sz, c: 0 };
                    if crate::rel_alu::ex2_x(b.gpr[crate::infer_call::gx(d)], x, a.gpr[crate::infer_call::gx(d)], v) {
                        let mut ts: Vec<(EV, i128)> = Vec::new();
                        ts.push((EV::Post(Var::G(d)), 1));
                        ts.push((EV::Pre(Var::G(d)), -1));
                        ts.push((EV::Pre(Var::S(o)), -(sz as i128)));
                        proof { assert(etsv(ts@) =~= seq![(EV::Post(Var::G(d)), 1int), (EV::Pre(Var::G(d)), -1int), (EV::Pre(Var::S(o)), -(sz as int))]); }
                        push_f(pe, LFX { ts, c: 0 });
                        proof { assert(lfs(pe@) =~= lfs(old(pe)@) + slot_sum(e, i, next, a@, b@)); }
                        return;
                    }
                }
            }
        }
    }
    proof { assert(lfs(pe@) =~= lfs(old(pe)@) + slot_sum(e, i, next, a@, b@)); }
}

/// `rep_eq(a, b, r, w)` appended.
fn rep_eq_x(a: &AbsState, b: &AbsState, r: Gpr, w: Width, pe: &mut Vec<LFX>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures lfs(final(pe)@) == lfs(old(pe)@) + rep_eq(a@, b@, r, w),
{
    let x = Aff { y: r, sy: 1, z: Gpr::Rcx, sz: crate::post_xv::wb_x(w) as i64, c: 0 };
    if ex_x(a, b, r, x) {
        push_f(pe, aff_eq_x(r, x));
        proof { assert(lfs(pe@) =~= lfs(old(pe)@) + rep_eq(a@, b@, r, w)); }
    } else {
        proof { assert(lfs(pe@) =~= lfs(old(pe)@) + rep_eq(a@, b@, r, w)); }
    }
}

pub fn p_xfer_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_xfer(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    if a.gpr.len() != 16 || b.gpr.len() != 16 || !wf_x(a) || !ranges_ok_x(a) || pc > u64::MAX - n {
        return None;
    }
    let ghost e = env(*img, *seed, depth as nat);
    let next = pc + n;
    let mut pe: Vec<LFX> = Vec::new();
    if let (Some(d), Some(x)) = (wd_x(i), aff_x(i)) {
        if ex_x(a, b, d, x) || exr_x(a, b, d, x) {
            push_f(&mut pe, aff_eq_x(d, x));
        }
    }
    proof { assert(lfs(pe@) =~= xf1(i, a@, b@)); }
    let ghost l1 = lfs(pe@);
    if let Some((d, x)) = eq_mem_x(img, seed, depth, i, next, a) {
        if eq_av_x(var_av_x(&b.gpr, &b.stk, d), var_av_x(&a.gpr, &a.stk, x)) {
            push_f(&mut pe, LFX { ts: d2_x(EV::Post(d), EV::Pre(x)), c: 0 });
        }
    }
    proof { assert(lfs(pe@) =~= l1 + xf2(e, i, pc, n as nat, a@, b@)); }
    let ghost l2 = lfs(pe@);
    match i {
        Instr::RepMovs { w } => {
            rep_eq_x(a, b, Gpr::Rdi, w, &mut pe);
            rep_eq_x(a, b, Gpr::Rsi, w, &mut pe);
        },
        Instr::RepStos { w } => rep_eq_x(a, b, Gpr::Rdi, w, &mut pe),
        _ => {},
    }
    proof { assert(lfs(pe@) =~= l2 + xf3(i, a@, b@)); }
    slot_sum_x(img, seed, depth, i, next, a, b, &mut pe);
    let r = PremX { pi: Vec::new(), pe, pc: Vec::new() };
    proof {
        let p = p_xfer(e, i, pc as u64, n as nat, a@, b@);
        assert(p.pe == xf1(i, a@, b@) + xf2(e, i, pc, n as nat, a@, b@) + xf3(i, a@, b@) + slot_sum(e, i, next, a@, b@));
        assert(r@.pi =~= p.pi);
        assert(r@.pc =~= p.pc);
        assert(r@.pe =~= p.pe);
    }
    Some(r)
}

// ---- L6: the frame ----

/// `gkill(..)(v)`.
fn gkill_x(i: Instr, sa: Option<Option<(Region, Range)>>, nb: u64, sk: Option<Option<(Region, Range)>>, nk: u64, a: &AbsState,
    v: Var, Ghost(e): Ghost<Env>, Ghost(pc): Ghost<u64>, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        a.gpr@.len() == 16, pc + n <= u64::MAX,
        sa == st_acc(e, i, (pc + n) as u64, a@), crate::rel_mem::st_mem(i) matches Some((_, w)) ==> nb == w,
        sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
        sk == st_acc_k(e, i, (pc + n) as u64, a@), crate::rel_keep::kst(i) matches Some((_, w)) ==> nk == w,
        sk matches Some(Some((_, rg))) ==> rg.hi + nk <= i128::MAX,
    ensures r == gkill(e, i, pc, n, a@)(v),
{
    let ghost next = (pc + n) as u64;
    let kill = match i {
        Instr::Jcc { .. } => false,
        Instr::Cmov { dst, .. } => eq_var(v, Var::G(dst)),
        _ => if mem_cls_x(i) {
            kill_x(i, sa, nb, v, Ghost(e), Ghost(next), Ghost(a@))
        } else if alu_cls_x(i) {
            match wd_x(i) { Some(d) => eq_var(v, Var::G(d)), None => false }
        } else if kcls_x(i) {
            kill_k_x(i, sk, nk, v, Ghost(e), Ghost(next), Ghost(a@))
        } else {
            !matches!(v, Var::L(_))
        },
    };
    proof { assert(kill == gkill(e, i, pc, n, a@)(v)); }
    kill
}

/// `sm96(z)`.
fn sm96_x(z: i128) -> (r: bool)
    ensures r == sm96(z),
{
    -0x1_0000_0000_0000_0000_0000_0000i128 < z && z < 0x1_0000_0000_0000_0000_0000_0000i128
}

/// `len_num(a, b, v)`.
fn len_num_x(a: &AbsState, b: &AbsState, v: Var) -> (r: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == len_num(a@, b@, v),
{
    let g = match v { Var::G(g) => g, _ => return false };
    let q = crate::taint_ops::gi(g) as usize;
    let (x, y) = (a.gpr[q], b.gpr[q]);
    let k = match x.kind { Kind::Ptr(Region::Len(k)) => k, _ => return false };
    if k >= a.lens.len() as u64 || !matches!(y.kind, Kind::Num) {
        return false;
    }
    let l = a.lens[k as usize];
    let (xl, xh, yl, yh) = (x.range.lo, x.range.hi, y.range.lo, y.range.hi);
    if !(sm96_x(l.0) && sm96_x(l.1) && sm96_x(xl) && sm96_x(xh) && sm96_x(yl) && sm96_x(yh)) {
        return false;
    }
    let m: i128 = 0x1_0000_0000_0000_0000i128;
    xh - xl < m && yh - yl < m && l.1 + xh - yl < m && yh - l.0 - xl < m
}

/// `gvars(a)[k]`.
fn gvar_x(a: &AbsState, k: usize) -> (r: Var)
    requires k < 16 + a.stk@.len() + a.lens@.len(),
    ensures r == gvars(a@)[k as int],
{
    let ns = a.stk.len();
    proof {
        let g = Seq::new(16, |q: int| Var::G(crate::decode_core::gpr_of(q as u8)));
        let s = a@.stk.map_values(|p: (i128, AbsVal)| Var::S(p.0));
        let l = Seq::new(a@.lens.len(), |q: int| Var::L(q as u64));
        assert(gvars(a@) == g + s + l);
    }
    if k < 16 {
        Var::G(crate::decode_core::gpr_of_x(k as u8))
    } else if k - 16 < ns {
        Var::S(a.stk[k - 16].0)
    } else {
        Var::L((k - 16 - ns) as u64)
    }
}

pub fn p_frame_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_frame(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    if a.gpr.len() != 16 || b.gpr.len() != 16 || !wf_x(a) || !ranges_ok_x(a) || pc > u64::MAX - n {
        return None;
    }
    let ns = a.stk.len();
    let nl = a.lens.len();
    if nl > usize::MAX - 16 || ns > usize::MAX - 16 - nl {
        return None;
    }
    let tot = 16 + ns + nl;
    let ghost e = env(*img, *seed, depth as nat);
    let ghost k = gkill(e, i, pc, n as nat, a@);
    let ghost pr = |v: Var| crate::gdom_prem::gkeep(a@, b@, k, v) || len_keep(a@, b@, k, v);
    let ghost fm = |v: Var| eq0(d2(EV::Post(v), EV::Pre(v)), 0);
    let ghost gv = gvars(a@);
    let next = pc + n;
    let (sa, nb) = st_acc_x(img, seed, depth, i, next, a);
    let (sk, nk) = st_acc_k_x(img, seed, depth, i, next, a);
    let mut pe: Vec<LFX> = Vec::new();
    let mut j: usize = 0;
    proof { assert(gv.len() == tot); assert(lfs(pe@) =~= gv.take(0).filter(pr).map_values(fm)); }
    while j < tot
        invariant
            j <= tot, tot == 16 + a.stk@.len() + a.lens@.len(), gv == gvars(a@), gv.len() == tot, a.gpr@.len() == 16, b.gpr@.len() == 16,
            pc + n <= u64::MAX, next == pc + n, e == env(*img, *seed, depth as nat), k == gkill(e, i, pc, n as nat, a@),
            pr == (|v: Var| crate::gdom_prem::gkeep(a@, b@, k, v) || len_keep(a@, b@, k, v)), fm == (|v: Var| eq0(d2(EV::Post(v), EV::Pre(v)), 0)),
            sa == st_acc(e, i, next, a@), crate::rel_mem::st_mem(i) matches Some((_, w)) ==> nb == w,
            sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
            sk == st_acc_k(e, i, next, a@), crate::rel_keep::kst(i) matches Some((_, w)) ==> nk == w,
            sk matches Some(Some((_, rg))) ==> rg.hi + nk <= i128::MAX,
            lfs(pe@) == gv.take(j as int).filter(pr).map_values(fm),
        decreases tot - j,
    {
        let v = gvar_x(a, j);
        let ghost old_pe = lfs(pe@);
        let kl = gkill_x(i, sa, nb, sk, nk, a, v, Ghost(e), Ghost(pc), Ghost(n as nat));
        if !kl && (compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, v) || compat_x(&b.gpr, &b.stk, &a.gpr, &a.stk, v) || len_num_x(a, b, v)) {
            push_f(&mut pe, LFX { ts: d2_x(EV::Post(v), EV::Pre(v)), c: 0 });
        }
        proof {
            reveal(Seq::filter);
            assert(gv.take(j as int + 1).drop_last() =~= gv.take(j as int));
            assert(gv.take(j as int + 1).last() == v);
            let f0 = gv.take(j as int).filter(pr);
            if pr(v) {
                assert(gv.take(j as int + 1).filter(pr) == f0.push(v));
                assert(f0.push(v).map_values(fm) =~= f0.map_values(fm).push(fm(v)));
            } else {
                assert(gv.take(j as int + 1).filter(pr) == f0);
            }
        }
        j += 1;
    }
    let r = PremX { pi: Vec::new(), pe, pc: Vec::new() };
    proof {
        let p = p_frame(e, i, pc, n as nat, a@, b@);
        assert(gv.take(tot as int) =~= gv);
        assert(r@.pi =~= p.pi);
        assert(r@.pc =~= p.pc);
        assert(r@.pe =~= p.pe);
    }
    Some(r)
}

} // verus!
