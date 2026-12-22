//! CT-ASM GDOM (docs/design/ct-asm.md §16.5, fill G2): the frame (L6), the exact effects (L5) and the remainders (L9)
//! hold over a step.
//! - `lemma_p_rem`: `st_p_rem`. `and $2^q-1`'s remainder, `shr`'s quotient (`sound_rel_alu::lemma_rel_gen_shift`) and
//!   the affine value mod 2^64, from what an ALU step writes (`sound_rel_alu::lemma_step_alu`).
//! - `lemma_p_xfer`, `lemma_p_frame`: L5 and L6. A store's or a load's slot is `judge_mem::acc`'s, and `acc` may bound
//!   an access by a fact of `a.rel` (`span_rel`), so both read `gctx`'s `rel::rel_ok` (COORD-CT50).
use crate::gdom::*;
use crate::rel::Var;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::{rel_ok, rep, val};
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{aff, alu_cls, ex, exr, gi, kill_alu, shr_t, wd, Aff};
#[cfg(verus_keep_ghost)]
use crate::rel_keep::kcls;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{eq_mem, keep_v, mem_cls};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::uv;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{step, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{wmod, wrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::s1_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::lemma_val_eq;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_alu::{frame_alu, lemma_exact, lemma_exec_alu, lemma_exr, lemma_rel_gen_shift, lemma_step_alu, lemma_uv_rep, val_alu};
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::{eq_ok, lemma_step_mem, pre_mem, same_at, step_ok_mem};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_div_pos_is_pos, lemma_fundamental_div_mod, lemma_mod_bound, lemma_mod_mod, lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, lemma_pow2_strictly_increases, pow2};

verus! {

// ---- short linear forms ----

proof fn lemma_gl1(n: spec_fn(EV) -> int, p: EV, x: int)
    ensures glin(n, seq![(p, x)]) == x * n(p),
{
    assert(seq![(p, x)].drop_last() =~= Seq::<(EV, int)>::empty());
    reveal_with_fuel(glin, 2);
}

proof fn lemma_gl2(n: spec_fn(EV) -> int, p: EV, x: int, q: EV, y: int)
    ensures glin(n, seq![(p, x), (q, y)]) == x * n(p) + y * n(q),
{
    assert(seq![(p, x), (q, y)].drop_last() =~= seq![(p, x)]);
    lemma_gl1(n, p, x);
}

pub proof fn lemma_gl3(n: spec_fn(EV) -> int, p: EV, x: int, q: EV, y: int, r: EV, z: int)
    ensures glin(n, seq![(p, x), (q, y), (r, z)]) == x * n(p) + y * n(q) + z * n(r),
{
    assert(seq![(p, x), (q, y), (r, z)].drop_last() =~= seq![(p, x), (q, y)]);
    lemma_gl2(n, p, x, q, y);
}

/// `p - q == 0` where `p` and `q` have one value.
proof fn lemma_d2_zero(n: spec_fn(EV) -> int, p: EV, q: EV)
    requires n(p) == n(q),
    ensures gzero(n, eq0(d2(p, q), 0)),
{
    lemma_gl2(n, p, 1, q, -1);
}

// ---- what the step does ----

/// `t` is the step's next state, and the facts of its group's step lemmas hold.
pub(crate) proof fn lemma_ctx_parts(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures
        at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
        s.gpr.len() == 16, 0 <= j < succ.len(), desc(e, f, succ[j].1, t),
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] succ[j].1.gpr[k], t.gpr[k]),
{
}

/// A register `i` does not write keeps its value (`r` and `d` distinct registers have distinct indices).
proof fn lemma_gi_ne(r: Gpr, d: Gpr)
    requires r != d,
    ensures gi(r) != gi(d), 0 <= gi(r) < 16,
{
    lemma_gpr_of(r);
    lemma_gpr_of(d);
}

/// A step leaving the memory alone leaves every slot.
proof fn lemma_same_mem(e: Env, f: Frame, s: MState, t: MState, v: Var)
    requires t.mem == s.mem, v matches Var::G(r) ==> t.gpr[gi(r)] == s.gpr[gi(r)],
    ensures same_at(e, f, s, t, v),
{
}

/// Every variable `gkill` spares has the same value after the step.
#[verifier::spinoff_prover]
proof fn lemma_gsame(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, v: Var)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), !gkill(e, i, pc, n, a)(v),
    ensures same_at(e, f, s, t, v),
{
    hide(step);
    hide(desc);
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    let next = (pc + n) as u64;
    match i {
        Instr::Jcc { c, t: tg } => {
            crate::sound_rel_ref::lemma_jcc_w(e, f, pc, a, s, c, tg, n, succ, t);
            lemma_same_mem(e, f, s, t, v);
        },
        Instr::Cmov { c, w, dst, src } => {
            assert(moved(i, f.b) == i);
            crate::sound_rel_ref::lemma_cmov_exec(ctx_of(e.img, e.seed, f.b), s, c, w, dst, src, n, t);
            if let Var::G(r) = v { lemma_gi_ne(r, dst); }
            lemma_same_mem(e, f, s, t, v);
        },
        _ => {
            if mem_cls(i) {
                let ev = step(ctx_of(e.img, e.seed, f.b), s)->Next_1;
                assert(pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j));
                lemma_step_mem(e, f, pc, a, s, i, n, succ, t, ev, j);
                assert(step_ok_mem(e, f, i, next, a, succ[j].1, s, t));
                if let Var::G(r) = v { lemma_gpr_of(r); }
            } else if alu_cls(i) {
                lemma_step_alu(e, f, pc, s, i, n, t);
                assert(frame_alu(i, s, t));
                if let Var::G(r) = v {
                    if let Some(d) = wd(i) { lemma_gi_ne(r, d); } else { lemma_gpr_of(r); }
                }
                lemma_same_mem(e, f, s, t, v);
            } else if kcls(i) {
                crate::sound_rel_keep::lemma_same_keep(e, f, pc, a, s, i, n, t, v);
            } else {
                assert(v is L);
            }
        },
    }
}

/// A variable `p_frame` names has one value before and after: a widened window reads the raw value as `a` does in
/// `s` (`desc(a, s)`), a narrowed one as `b` does in `t` (`desc(b, t)`, `at_succ`).
proof fn lemma_gkept(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, v: Var)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), crate::gdom_prem::gkeep(a, succ[j].1, gkill(e, i, pc, n, a), v),
    ensures val(e, f, succ[j].1, t, v) == val(e, f, a, s, v),
{
    let b = succ[j].1;
    lemma_gsame(e, f, pc, a, s, i, n, succ, t, j, v);
    if keep_v(a, b, gkill(e, i, pc, n, a), v) {
        lemma_val_eq(e, f, a, a, b, s, v);
    } else {
        lemma_val_eq(e, f, b, b, a, t, v);
    }
    if let Var::G(r) = v { lemma_gpr_of(r); }
}

/// LENREL2: under `len_num`, register `r`'s `Len(k)` representative `len_k + o` and its number one are equal: both are
/// congruent to `x` mod 2^64, and the windows with `len_k`'s range put them under 2^64 apart.
proof fn lemma_len_rep(f: Frame, a: AbsSt, b: AbsSt, r: Gpr, x: u64)
    requires len_num(a, b, Var::G(r)), lens_ok(f, a.lens), val_ok(f, a.gpr[gi(r)], x), val_ok(f, b.gpr[gi(r)], x),
    ensures rep(f, b.gpr[gi(r)], x) == rep(f, a.gpr[gi(r)], x),
{
    reveal(lens_ok);
    let m = two64();
    let (xa, yb) = (a.gpr[gi(r)], b.gpr[gi(r)]);
    let k = choose|k: u64| xa.kind == Kind::Ptr(Region::Len(k));
    let l = a.lens[k as int];
    let rg = Region::Len(k);
    assert(l.0 <= f.views[k as int].1 <= l.1);
    let o = choose|o: int| #[trigger] ptr_off(f, rg, o, x) && xa.range.lo <= o <= xa.range.hi && lt_ok(f, xa.range.lt, o);
    let p = base(f, rg) + o;
    lemma_fundamental_div_mod(p, m);
    let q = p / m;
    assert(x as int == p % m);
    assert(x as int - base(f, rg) - xa.range.lo == m * (-q) + (o - xa.range.lo));
    lemma_mod_multiples_vanish(-q, o - xa.range.lo, m);
    lemma_small_mod((o - xa.range.lo) as nat, m as nat);
    assert(rep(f, xa, x) == p);
    crate::sound_rel::lemma_rep_num(f, yb, yb, x);
    crate::sound_val::lemma_win_val(f, yb, x);
    let w = num_rep(yb.range, x);
    assert(yb.range.lo <= w <= yb.range.hi);
    assert(p - w == m * q || p - w == m * (q + 1));
    assert(p - w < m && w - p < m);
    assert(p == w) by (nonlinear_arith)
        requires m > 0, p - w < m, w - p < m, p - w == m * q || p - w == m * (q + 1);
}

/// A register `len_keep` names has one value before and after.
proof fn lemma_len_kept(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, v: Var)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), len_keep(a, succ[j].1, gkill(e, i, pc, n, a), v),
    ensures val(e, f, succ[j].1, t, v) == val(e, f, a, s, v),
{
    let b = succ[j].1;
    lemma_gsame(e, f, pc, a, s, i, n, succ, t, j, v);
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    if let Var::G(r) = v {
        lemma_gpr_of(r);
        assert(0 <= gi(r) < 16);
        lemma_len_rep(f, a, b, r, s.gpr[gi(r)]);
    }
}

// ---- L6: the frame ----

#[verifier::spinoff_prover]
proof fn lemma_p_frame_at(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures prem_holds(nu2(e, f, a, s, succ[j].1, t), p_frame(e, i, pc, n, a, succ[j].1)),
{
    let b = succ[j].1;
    let k = gkill(e, i, pc, n, a);
    let nn = nu2(e, f, a, s, b, t);
    let pr = |v: Var| crate::gdom_prem::gkeep(a, b, k, v) || len_keep(a, b, k, v);
    let fl = gvars(a).filter(pr);
    let p = p_frame(e, i, pc, n, a, b);
    assert(p.pe == fl.map_values(|v: Var| eq0(d2(EV::Post(v), EV::Pre(v)), 0)));
    assert forall|q: int| 0 <= q < p.pe.len() implies gzero(nn, #[trigger] p.pe[q]) by {
        gvars(a).lemma_filter_pred(pr, q);
        let v = fl[q];
        if crate::gdom_prem::gkeep(a, b, k, v) {
            lemma_gkept(e, f, pc, a, s, i, n, succ, t, j, v);
        } else {
            lemma_len_kept(e, f, pc, a, s, i, n, succ, t, j, v);
        }
        lemma_d2_zero(nn, EV::Post(v), EV::Pre(v));
    }
}

/// L6.
pub proof fn lemma_p_frame()
    ensures st_p_frame(),
{
    assert forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) implies prem_holds(nu2(e, f, a, s, succ[j].1, t), p_frame(e, i, pc, n, a, succ[j].1)) by {
        lemma_p_frame_at(e, f, pc, a, s, i, n, succ, t, j);
    }
}

// ---- L5: exact effects ----

/// `aff_eq(d, x)` holds where `d`'s new representative is `x`'s value over the old ones.
proof fn lemma_aff_eq(n: spec_fn(EV) -> int, d: Gpr, x: Aff)
    requires n(EV::Post(Var::G(d))) == x.sy * n(EV::Pre(Var::G(x.y))) + x.sz * n(EV::Pre(Var::G(x.z))) + x.c,
    ensures gzero(n, aff_eq(d, x)),
{
    let (vd, vy, vz) = (n(EV::Post(Var::G(d))), n(EV::Pre(Var::G(x.y))), n(EV::Pre(Var::G(x.z))));
    lemma_gl3(n, EV::Post(Var::G(d)), 1, EV::Pre(Var::G(x.y)), -(x.sy as int), EV::Pre(Var::G(x.z)), -(x.sz as int));
    assert(1 * vd + -(x.sy as int) * vy + -(x.sz as int) * vz + -(x.c as int) == 0) by (nonlinear_arith)
        requires vd == x.sy * vy + x.sz * vz + x.c;
}

/// An exact affine write: `d`'s new representative is the affine value of the old ones.
proof fn lemma_exact_at(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, d: Gpr, x: Aff)
    requires
        ex(a, b, d, x), forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        t.gpr[gi(d)] == wrap(x.sy * s.gpr[gi(x.y)] + x.sz * s.gpr[gi(x.z)] + x.c),
    ensures gzero(nu2(e, f, a, s, b, t), aff_eq(d, x)),
{
    lemma_gpr_of(x.y);
    lemma_gpr_of(x.z);
    lemma_exact(f, b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)], t.gpr[gi(d)], s.gpr[gi(x.y)], s.gpr[gi(x.z)]);
    lemma_aff_eq(nu2(e, f, a, s, b, t), d, x);
}

/// `rep movs`/`rep stos` move `rdi` (and `movs` `rsi`) by `rcx` elements: `wrap(r + rcx * w)`.
#[verifier::spinoff_prover]
proof fn lemma_rep_regs(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, w: Width)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), i == (Instr::RepMovs { w }) || i == (Instr::RepStos { w }),
        s.gpr.len() == 16, step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures
        t.gpr[7] == wrap(1 * s.gpr[7] + (width_bytes(w) as i64) * s.gpr[1] + 0),
        i is RepMovs ==> t.gpr[6] == wrap(1 * s.gpr[6] + (width_bytes(w) as i64) * s.gpr[1] + 0),
{
    hide(step);
    hide(at_pc);
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    crate::sound_rel_keep::lemma_exec_keep(e, f, pc, s, i, n, t);
    let u = s1_alu_mov(s, n);
    assert(crate::sem::exec_str(ctx_of(e.img, e.seed, f.b), i, u) matches Some((t2, _)) && t2 == t);
    reveal(crate::sem::exec_str);
    lemma_str_regs(ctx_of(e.img, e.seed, f.b), i, u, t, w);
}

/// `exec_str`'s registers: `rdi` (and `movs`'s `rsi`) moved by `rcx` elements.
#[verifier::spinoff_prover]
proof fn lemma_str_regs(ctx: crate::sem::Ctx, i: Instr, u: MState, t: MState, w: Width)
    requires i == (Instr::RepMovs { w }) || i == (Instr::RepStos { w }), u.gpr.len() == 16,
        crate::sem_str::exec_str(ctx, i, u) matches Some((t2, _)) && t2 == t,
    ensures
        t.gpr[7] == wrap(1 * u.gpr[7] + (width_bytes(w) as i64) * u.gpr[1] + 0),
        i is RepMovs ==> t.gpr[6] == wrap(1 * u.gpr[6] + (width_bytes(w) as i64) * u.gpr[1] + 0),
{
    hide(crate::sem_str::copy_fwd);
    hide(crate::sem_str::fill_fwd);
    let k = u.gpr[1] as nat;
    let eb = width_bytes(w);
    assert(w != Width::W16);
    assert((width_bytes(w) as i64) as int == eb);
    if k == 0 {
        lemma_small_mod(u.gpr[7] as nat, 0x1_0000_0000_0000_0000nat);
        lemma_small_mod(u.gpr[6] as nat, 0x1_0000_0000_0000_0000nat);
        assert(t.gpr == u.gpr);
    } else {
        assert(k * eb == eb * k) by (nonlinear_arith);
    }
}

/// `p_xfer`'s affine part.
proof fn lemma_x1(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, d: Gpr, x: Aff)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), wd(i) == Some(d), aff(i) == Some(x), ex(a, succ[j].1, d, x) || exr(a, succ[j].1, d, x),
    ensures gzero(nu2(e, f, a, s, succ[j].1, t), aff_eq(d, x)),
{
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    assert(alu_cls(i));
    lemma_step_alu(e, f, pc, s, i, n, t);
    assert(val_alu(i, s, t));
    if ex(a, succ[j].1, d, x) {
        lemma_exact_at(e, f, a, s, succ[j].1, t, d, x);
    } else {
        lemma_exr(e, f, a, s, succ[j].1, t, d, x);
        lemma_aff_eq(nu2(e, f, a, s, succ[j].1, t), d, x);
    }
}

/// `p_xfer`'s spill or reload part.
proof fn lemma_x2(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, d: Var, x: Var)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), eq_mem(e, i, (pc + n) as u64, a) == Some((d, x)),
    ensures gzero(nu2(e, f, a, s, succ[j].1, t), eq0(d2(EV::Post(d), EV::Pre(x)), 0)),
{
    hide(step);
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    assert(mem_cls(i));
    let ev = step(ctx_of(e.img, e.seed, f.b), s)->Next_1;
    assert(pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j));
    lemma_step_mem(e, f, pc, a, s, i, n, succ, t, ev, j);
    assert(eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t));
    lemma_d2_zero(nu2(e, f, a, s, succ[j].1, t), EV::Post(d), EV::Pre(x));
}

/// `p_xfer`'s `rep` part.
proof fn lemma_x3(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, r: Gpr, w: Width)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), i == (Instr::RepMovs { w }) || i == (Instr::RepStos { w }),
        r == Gpr::Rdi || (r == Gpr::Rsi && i is RepMovs),
    ensures forall|q: int| 0 <= q < rep_eq(a, succ[j].1, r, w).len() ==> gzero(nu2(e, f, a, s, succ[j].1, t), #[trigger] rep_eq(a, succ[j].1, r, w)[q]),
{
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    let x = Aff { y: r, sy: 1, z: Gpr::Rcx, sz: width_bytes(w) as i64, c: 0 };
    if ex(a, succ[j].1, r, x) {
        lemma_rep_regs(e, f, pc, s, i, n, t, w);
        lemma_exact_at(e, f, a, s, succ[j].1, t, r, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_p_xfer_at(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures prem_holds(nu2(e, f, a, s, succ[j].1, t), p_xfer(e, i, pc, n, a, succ[j].1)),
{
    let b = succ[j].1;
    let nn = nu2(e, f, a, s, b, t);
    let x1 = match (wd(i), aff(i)) {
        (Some(d), Some(x)) => if ex(a, b, d, x) || exr(a, b, d, x) { seq![aff_eq(d, x)] } else { seq![] },
        _ => seq![],
    };
    let x2 = match eq_mem(e, i, (pc + n) as u64, a) {
        Some((d, x)) => if crate::rel::var_av(b.gpr, b.stk, d) == crate::rel::var_av(a.gpr, a.stk, x) { seq![eq0(d2(EV::Post(d), EV::Pre(x)), 0)] } else { seq![] },
        None => seq![],
    };
    let x3 = match i {
        Instr::RepMovs { w } => rep_eq(a, b, Gpr::Rdi, w) + rep_eq(a, b, Gpr::Rsi, w),
        Instr::RepStos { w } => rep_eq(a, b, Gpr::Rdi, w),
        _ => seq![],
    };
    let p = p_xfer(e, i, pc, n, a, b);
    let x4 = slot_sum(e, i, (pc + n) as u64, a, b);
    assert(p.pe == x1 + x2 + x3 + x4);
    crate::gdom_eff_slot::lemma_slot_sum(e, f, pc, a, s, i, n, succ, t, j);
    assert forall|q: int| 0 <= q < x1.len() implies gzero(nn, #[trigger] x1[q]) by {
        if let (Some(d), Some(x)) = (wd(i), aff(i)) {
            if ex(a, b, d, x) || exr(a, b, d, x) { lemma_x1(e, f, pc, a, s, i, n, succ, t, j, d, x); }
        }
    }
    assert forall|q: int| 0 <= q < x2.len() implies gzero(nn, #[trigger] x2[q]) by {
        if let Some((d, x)) = eq_mem(e, i, (pc + n) as u64, a) { lemma_x2(e, f, pc, a, s, i, n, succ, t, j, d, x); }
    }
    assert forall|q: int| 0 <= q < x3.len() implies gzero(nn, #[trigger] x3[q]) by {
        match i {
            Instr::RepMovs { w } => {
                lemma_x3(e, f, pc, a, s, i, n, succ, t, j, Gpr::Rdi, w);
                lemma_x3(e, f, pc, a, s, i, n, succ, t, j, Gpr::Rsi, w);
                let r0 = rep_eq(a, b, Gpr::Rdi, w);
                if q < r0.len() { assert(x3[q] == r0[q]); } else { assert(x3[q] == rep_eq(a, b, Gpr::Rsi, w)[q - r0.len()]); }
            },
            Instr::RepStos { w } => {
                lemma_x3(e, f, pc, a, s, i, n, succ, t, j, Gpr::Rdi, w);
                assert(x3[q] == rep_eq(a, b, Gpr::Rdi, w)[q]);
            },
            _ => {},
        }
    }
    assert forall|q: int| 0 <= q < p.pe.len() implies gzero(nn, #[trigger] p.pe[q]) by {
        if q < x1.len() { assert(p.pe[q] == x1[q]); }
        else if q < x1.len() + x2.len() { assert(p.pe[q] == x2[q - x1.len()]); }
        else if q < x1.len() + x2.len() + x3.len() { assert(p.pe[q] == x3[q - x1.len() - x2.len()]); }
        else { assert(p.pe[q] == x4[q - x1.len() - x2.len() - x3.len()]); }
    }
}

/// L5.
pub proof fn lemma_p_xfer()
    ensures st_p_xfer(),
{
    assert forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) implies prem_holds(nu2(e, f, a, s, succ[j].1, t), p_xfer(e, i, pc, n, a, succ[j].1)) by {
        lemma_p_xfer_at(e, f, pc, a, s, i, n, succ, t, j);
    }
}

// ---- L9: remainders, quotients, wrap ----

/// `and $2^q-1, d` leaves `d mod 2^q`.
#[verifier::spinoff_prover]
proof fn lemma_andm_val(i: Instr, u: MState, t: MState, d: Gpr, q: nat)
    requires andm(i) == Some((d, q)), u.gpr.len() == 16, crate::sem_alu::alu_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr[gi(d)] as int == u.gpr[gi(d)] as int % pow2(q) as int,
{
    hide(crate::sem_alu::alu_flags);
    lemma_gpr_of(d);
    lemma2_to64();
    if let Instr::Alu { op, w, dst, src: Opnd::Imm(k) } = i {
        let qq = choose|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1;
        assert(qq == q);
        let m = wmod(w);
        let old = u.gpr[gi(d)];
        let a1 = (old as nat % m) as u64;
        lemma_pow2_pos(q);
        lemma_pow2_strictly_increases(q, 63);
        if w == Width::W4 { lemma_pow2_strictly_increases(q, 32); }
        assert(pow2(q) - 1 < m);
        lemma_small_mod((pow2(q) - 1) as nat, m);
        let b1 = (k as int % m as int) as u64;
        assert(b1 as int == pow2(q) - 1);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(a1, q);
        assert(vstd::bits::low_bits_mask(q) == b1);
        assert(pow2(q) <= u64::MAX);
        let r = a1 & b1;
        assert(r as int == a1 as int % pow2(q) as int);
        lemma_mod_bound(a1 as int, pow2(q) as int);
        lemma_small_mod(r as nat, m);
        if w == Width::W8 {
            lemma_small_mod(old as nat, m);
        } else {
            lemma_pow2_pos((32 - q) as nat);
            vstd::arithmetic::power2::lemma_pow2_adds(q, (32 - q) as nat);
            assert(pow2(32) == m);
            lemma_mod_mod(old as int, pow2(q) as int, pow2((32 - q) as nat) as int);
            lemma_small_mod(r as nat, 0x1_0000_0000nat);
        }
    }
}

/// `x mod 2^q` is at most `x`, at most `2^q - 1`, and congruent to `x`.
proof fn lemma_rem_facts(x: int, y: int, m: int)
    requires x >= 0, m > 0, y == x % m,
    ensures y <= x, y <= m - 1, (y - x) % m == 0,
{
    lemma_fundamental_div_mod(x, m);
    lemma_mod_bound(x, m);
    let k = x / m;
    lemma_div_pos_is_pos(x, m);
    assert(y - x == (-k) * m) by (nonlinear_arith) requires x == m * k + y;
    assert(y <= x) by (nonlinear_arith) requires x == m * k + y, k >= 0, m > 0;
    lemma_mod_multiples_basic(-k, m);
}

/// The base a representative leaves out: a region's, none for a number or a length.
pub open spec fn wb(f: Frame, v: AbsVal) -> int { match v.kind { Kind::Ptr(r) => if r is Len { 0 } else { base(f, r) }, _ => 0 } }

/// `wbal`'s bases cancel.
proof fn lemma_wbal(f: Frame, vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal)
    requires wbal(vd, x, vy, vz),
    ensures x.sy * wb(f, vy) + x.sz * wb(f, vz) == wb(f, vd),
{
    let (by, bz) = (wb(f, vy), wb(f, vz));
    let (sy, sz) = (x.sy as int, x.sz as int);
    assert(sy == 0 || by == 0 ==> sy * by == 0) by (nonlinear_arith);
    assert(sz == 0 || bz == 0 ==> sz * bz == 0) by (nonlinear_arith);
    assert(sy == 1 ==> sy * by == by) by (nonlinear_arith);
    assert(sz == 1 ==> sz * bz == bz) by (nonlinear_arith);
    assert(sy + sz == 0 && by == bz ==> sy * by + sz * bz == 0) by (nonlinear_arith);
}

/// A number's, a length's or a pointer's representative is its value less the base mod 2^64.
proof fn lemma_num_rep(f: Frame, v: AbsVal, x: u64)
    requires v.kind is Num || v.kind is Ptr,
    ensures (rep(f, v, x) + wb(f, v) - x as int) % 0x1_0000_0000_0000_0000 == 0,
{
    let m = 0x1_0000_0000_0000_0000int;
    let bs = if let Kind::Ptr(r) = v.kind { base(f, r) } else { 0 };
    let z = x as int - bs - v.range.lo;
    lemma_fundamental_div_mod(z, m);
    let k = z / m;
    let r = rep(f, v, x) + wb(f, v);
    assert(r == bs + v.range.lo + z % m);
    assert(r - x as int == (-k) * m) by (nonlinear_arith) requires z == m * k + z % m, r == bs + v.range.lo + z % m, z == x as int - bs - v.range.lo;
    lemma_mod_multiples_basic(-k, m);
}

/// `lemma_num_rep`'s multiple of 2^64.
pub proof fn lemma_rep_k(f: Frame, v: AbsVal, x: u64) -> (k: int)
    requires v.kind is Num || v.kind is Ptr,
    ensures rep(f, v, x) + wb(f, v) - x as int == 0x1_0000_0000_0000_0000 * k,
{
    lemma_num_rep(f, v, x);
    lemma_fundamental_div_mod(rep(f, v, x) + wb(f, v) - x as int, 0x1_0000_0000_0000_0000);
    (rep(f, v, x) + wb(f, v) - x as int) / 0x1_0000_0000_0000_0000
}

/// `wrap_cong`'s congruence: the 64-bit affine value mod 2^64.
#[verifier::spinoff_prover]
proof fn lemma_wrap_at(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, d: Gpr, x: Aff)
    requires
        wbal(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)]),
        t.gpr[gi(d)] == wrap(x.sy * s.gpr[gi(x.y)] + x.sz * s.gpr[gi(x.z)] + x.c),
    ensures gcong(nu2(e, f, a, s, b, t), LC { ts: aff_eq(d, x).ts, t: 64, r: -aff_eq(d, x).c }),
{
    let nn = nu2(e, f, a, s, b, t);
    let m = 0x1_0000_0000_0000_0000int;
    let (pd, py, pz) = (EV::Post(Var::G(d)), EV::Pre(Var::G(x.y)), EV::Pre(Var::G(x.z)));
    lemma_gl3(nn, pd, 1, py, -(x.sy as int), pz, -(x.sz as int));
    lemma2_to64();
    let (td, sy, sz) = (t.gpr[gi(d)] as int, s.gpr[gi(x.y)] as int, s.gpr[gi(x.z)] as int);
    let (vd, vy, vz) = (nn(pd), nn(py), nn(pz));
    let (ad, ay, az) = (b.gpr[gi(d)], a.gpr[gi(x.y)], a.gpr[gi(x.z)]);
    let (bd, by, bz) = (wb(f, ad), wb(f, ay), wb(f, az));
    lemma_wbal(f, ad, x, ay, az);
    let kd = lemma_rep_k(f, ad, t.gpr[gi(d)]);
    let ky = if x.sy != 0 { lemma_rep_k(f, ay, s.gpr[gi(x.y)]) } else { 0 };
    let kz = if x.sz != 0 { lemma_rep_k(f, az, s.gpr[gi(x.z)]) } else { 0 };
    let w = x.sy * sy + x.sz * sz + x.c;
    lemma_fundamental_div_mod(w, m);
    let kw = w / m;
    let g = vd - x.sy * vy - x.sz * vz - x.c;
    assert(x.sy * vy == x.sy * sy - x.sy * by + m * (x.sy * ky)) by (nonlinear_arith)
        requires x.sy == 0 || vy + by - sy == m * ky;
    assert(x.sz * vz == x.sz * sz - x.sz * bz + m * (x.sz * kz)) by (nonlinear_arith)
        requires x.sz == 0 || vz + bz - sz == m * kz;
    assert(g == m * (kd - kw - x.sy * ky - x.sz * kz)) by (nonlinear_arith)
        requires vd + bd - td == m * kd, td == w - m * kw, w == x.sy * sy + x.sz * sz + x.c, x.sy * by + x.sz * bz == bd,
            x.sy * vy == x.sy * sy - x.sy * by + m * (x.sy * ky), x.sz * vz == x.sz * sz - x.sz * bz + m * (x.sz * kz),
            g == vd - x.sy * vy - x.sz * vz - x.c;
    lemma_mod_multiples_basic(kd - kw - x.sy * ky - x.sz * kz, m);
    assert(1 * vd + -(x.sy as int) * vy + -(x.sz as int) * vz - x.c == g) by (nonlinear_arith)
        requires g == vd - x.sy * vy - x.sz * vz - x.c;
}

/// `and $2^q-1` is an ALU form writing `d`.
proof fn lemma_andm_cls(i: Instr, d: Gpr, q: nat)
    requires andm(i) == Some((d, q)),
    ensures alu_cls(i), 1 <= q <= 62,
{
}

/// What a step of `and $2^q-1, d` writes.
#[verifier::spinoff_prover]
proof fn lemma_andm_step(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, d: Gpr, q: nat)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), andm(i) == Some((d, q)), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures t.gpr[gi(d)] as int == s.gpr[gi(d)] as int % pow2(q) as int, 1 <= q <= 62,
{
    hide(step);
    hide(at_pc);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::sem_alu::alu_exec);
    lemma_andm_cls(i, d, q);
    lemma_exec_alu(e, f, pc, s, i, n, t);
    lemma_andm_val(i, s1_alu_mov(s, n), t, d, q);
}

/// The `and` facts from `Post = Pre mod 2^q`.
proof fn lemma_r1_lin(nn: spec_fn(EV) -> int, pd: EV, qd: EV, q: nat)
    requires nn(qd) >= 0, nn(pd) == nn(qd) % pow2(q) as int, q <= 64,
    ensures
        gholds(nn, LF { ts: d2(pd, qd), c: 0 }),
        gholds(nn, LF { ts: seq![(pd, 1int)], c: -(pow2(q) - 1) }),
        gcong(nn, LC { ts: d2(pd, qd), t: q, r: 0 }),
{
    lemma_pow2_pos(q);
    lemma_rem_facts(nn(qd), nn(pd), pow2(q) as int);
    lemma_gl2(nn, pd, 1, qd, -1);
    lemma_gl1(nn, pd, 1);
}

/// `p_rem`'s `and` part.
#[verifier::spinoff_prover]
proof fn lemma_r1(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, d: Gpr, q: nat)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), andm(i) == Some((d, q)), uv(a.gpr[gi(d)]), uv(succ[j].1.gpr[gi(d)]),
    ensures ({
        let nn = nu2(e, f, a, s, succ[j].1, t);
        let x = d2(EV::Post(Var::G(d)), EV::Pre(Var::G(d)));
        &&& gholds(nn, LF { ts: x, c: 0 })
        &&& gholds(nn, LF { ts: seq![(EV::Post(Var::G(d)), 1int)], c: -(pow2(q) - 1) })
        &&& gcong(nn, LC { ts: x, t: q, r: 0 })
    }),
{
    hide(gctx);
    hide(desc);
    hide(step);
    hide(andm);
    hide(rep);
    hide(uv);
    hide(at_pc);
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    let b = succ[j].1;
    let nn = nu2(e, f, a, s, b, t);
    lemma_gpr_of(d);
    lemma_andm_step(e, f, pc, s, i, n, t, d, q);
    assert(val_ok(f, b.gpr[gi(d)], t.gpr[gi(d)]));
    lemma_uv_rep(f, a.gpr[gi(d)], s.gpr[gi(d)]);
    lemma_uv_rep(f, b.gpr[gi(d)], t.gpr[gi(d)]);
    lemma_r1_lin(nn, EV::Post(Var::G(d)), EV::Pre(Var::G(d)), q);
}

/// `shr $k` is an ALU form, `1 <= k <= 16`, and writes `s[d] / 2^k`.
proof fn lemma_shr_val(i: Instr, s: MState, t: MState, d: Gpr, k: u8)
    requires shr_t(i) == Some(k), wd(i) == Some(d),
    ensures alu_cls(i), 1 <= k <= 16, val_alu(i, s, t) ==> t.gpr[gi(d)] as int == s.gpr[gi(d)] as int / pow2(k as nat) as int,
{
}

/// What a step of `shr $k, d` writes.
#[verifier::spinoff_prover]
proof fn lemma_shr_step(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, d: Gpr, k: u8)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), shr_t(i) == Some(k), wd(i) == Some(d),
        s.gpr.len() == 16, step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures t.gpr[gi(d)] as int == s.gpr[gi(d)] as int / pow2(k as nat) as int, 1 <= k <= 16,
{
    hide(step);
    hide(at_pc);
    hide(val_alu);
    hide(shr_t);
    lemma_shr_val(i, s, t, d, k);
    lemma_step_alu(e, f, pc, s, i, n, t);
}

/// The `shr` facts from `2^k*Post <= Pre <= 2^k*Post + 2^k - 1`.
proof fn lemma_r2_lin(nn: spec_fn(EV) -> int, pd: EV, qd: EV, k: u8, y: int, x: int)
    requires nn(pd) == y, nn(qd) == x, x >= pow2(k as nat) * y, x <= pow2(k as nat) * y + pow2(k as nat) - 1,
    ensures ({
        let m = pow2(k as nat) as int;
        &&& gholds(nn, LF { ts: seq![(pd, m), (qd, -1int)], c: 0 })
        &&& gholds(nn, LF { ts: sc(seq![(pd, m), (qd, -1int)], -1), c: -(m - 1) })
    }),
{
    let m = pow2(k as nat) as int;
    let xs = seq![(pd, m), (qd, -1int)];
    assert(sc(xs, -1) =~= seq![(pd, -1 * m), (qd, -1 * -1int)]);
    lemma_gl2(nn, pd, m, qd, -1);
    lemma_gl2(nn, pd, -1 * m, qd, -1 * -1int);
    assert((-1 * m) * y == -(m * y)) by (nonlinear_arith);
}

/// `shr $k, d`'s representatives: `2^k*Post <= Pre <= 2^k*Post + 2^k - 1`.
#[verifier::spinoff_prover]
proof fn lemma_shr_reps(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, d: Gpr, k: u8)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), shr_t(i) == Some(k), wd(i) == Some(d), uv(a.gpr[gi(d)]), uv(succ[j].1.gpr[gi(d)]),
    ensures
        rep(f, a.gpr[gi(d)], s.gpr[gi(d)]) >= pow2(k as nat) * rep(f, succ[j].1.gpr[gi(d)], t.gpr[gi(d)]),
        rep(f, a.gpr[gi(d)], s.gpr[gi(d)]) <= pow2(k as nat) * rep(f, succ[j].1.gpr[gi(d)], t.gpr[gi(d)]) + pow2(k as nat) - 1,
{
    hide(gctx);
    hide(desc);
    hide(step);
    hide(shr_t);
    hide(rep);
    hide(uv);
    hide(at_pc);
    lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    let b = succ[j].1;
    lemma_gpr_of(d);
    lemma_shr_step(e, f, pc, s, i, n, t, d, k);
    assert(val_ok(f, b.gpr[gi(d)], t.gpr[gi(d)]));
    lemma_rel_gen_shift(f, a.gpr[gi(d)], b.gpr[gi(d)], s.gpr[gi(d)], t.gpr[gi(d)], k);
}

/// `p_rem`'s `shr` part.
#[verifier::spinoff_prover]
proof fn lemma_r2(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int, d: Gpr, k: u8)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), shr_t(i) == Some(k), wd(i) == Some(d), uv(a.gpr[gi(d)]), uv(succ[j].1.gpr[gi(d)]),
    ensures ({
        let nn = nu2(e, f, a, s, succ[j].1, t);
        let m = pow2(k as nat) as int;
        let x = seq![(EV::Post(Var::G(d)), m), (EV::Pre(Var::G(d)), -1int)];
        &&& gholds(nn, LF { ts: x, c: 0 })
        &&& gholds(nn, LF { ts: sc(x, -1), c: -(m - 1) })
    }),
{
    hide(gctx);
    hide(rep);
    lemma_shr_reps(e, f, pc, a, s, i, n, succ, t, j, d, k);
    let b = succ[j].1;
    let y = rep(f, b.gpr[gi(d)], t.gpr[gi(d)]);
    let x = rep(f, a.gpr[gi(d)], s.gpr[gi(d)]);
    lemma_r2_lin(nu2(e, f, a, s, b, t), EV::Post(Var::G(d)), EV::Pre(Var::G(d)), k, y, x);
}

/// `p_rem`'s wrap part.
proof fn lemma_r3(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures forall|q: int| 0 <= q < wrap_cong(i, a, succ[j].1).len() ==> gcong(nu2(e, f, a, s, succ[j].1, t), #[trigger] wrap_cong(i, a, succ[j].1)[q]),
{
    let b = succ[j].1;
    if let (Some(d), Some(x)) = (wd(i), aff(i)) {
        if wbal(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)]) {
            lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
            assert(alu_cls(i));
            lemma_step_alu(e, f, pc, s, i, n, t);
            assert(val_alu(i, s, t));
            lemma_wrap_at(e, f, a, s, b, t, d, x);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_p_rem_at(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures prem_holds(nu2(e, f, a, s, succ[j].1, t), p_rem(i, a, succ[j].1)),
{
    lemma_p_rem_pi(e, f, pc, a, s, i, n, succ, t, j);
    lemma_p_rem_pc(e, f, pc, a, s, i, n, succ, t, j);
}

/// `rem_r1`'s rows and congruence hold (split from `lemma_p_rem_at` for rlimit).
#[verifier::spinoff_prover]
proof fn lemma_p_rem_r1(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures
        forall|q: int| 0 <= q < rem_r1(i, a, succ[j].1).0.len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] rem_r1(i, a, succ[j].1).0[q]),
        forall|q: int| 0 <= q < rem_r1(i, a, succ[j].1).1.len() ==> gcong(nu2(e, f, a, s, succ[j].1, t), #[trigger] rem_r1(i, a, succ[j].1).1[q]),
{
    hide(gctx);
    hide(gholds);
    hide(gcong);
    hide(nu2);
    hide(uv);
    hide(andm);
    let b = succ[j].1;
    if let Some((d, qq)) = andm(i) {
        if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) { lemma_r1(e, f, pc, a, s, i, n, succ, t, j, d, qq); }
    }
}

/// `rem_r2`'s rows hold (split from `lemma_p_rem_at` for rlimit).
#[verifier::spinoff_prover]
proof fn lemma_p_rem_r2(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures forall|q: int| 0 <= q < rem_r2(i, a, succ[j].1).len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] rem_r2(i, a, succ[j].1)[q]),
{
    hide(gctx);
    hide(gholds);
    hide(nu2);
    hide(uv);
    hide(shr_t);
    hide(wd);
    hide(sc);
    let b = succ[j].1;
    if let (Some(k), Some(d)) = (shr_t(i), wd(i)) {
        if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) { lemma_r2(e, f, pc, a, s, i, n, succ, t, j, d, k); }
    }
}

/// `lemma_p_rem_at`'s rows (split for rlimit).
proof fn lemma_p_rem_pi(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures forall|q: int| 0 <= q < p_rem(i, a, succ[j].1).pi.len() ==> gholds(nu2(e, f, a, s, succ[j].1, t), #[trigger] p_rem(i, a, succ[j].1).pi[q]),
{
    hide(gctx);
    let b = succ[j].1;
    let nn = nu2(e, f, a, s, succ[j].1, t);
    let p = p_rem(i, a, b);
    let r1 = rem_r1(i, a, b);
    let r2 = rem_r2(i, a, b);
    let r4 = rem_and(i, a, b);
    lemma_p_rem_r1(e, f, pc, a, s, i, n, succ, t, j);
    lemma_p_rem_r2(e, f, pc, a, s, i, n, succ, t, j);
    crate::gdom_edge_and::lemma_edge_and(e, f, pc, a, s, i, n, succ, t, j);
    assert(p.pi == r1.0 + r2 + r4.0);
    assert forall|q: int| 0 <= q < p.pi.len() implies gholds(nn, #[trigger] p.pi[q]) by {
        if q < r1.0.len() { assert(p.pi[q] == r1.0[q]); }
        else if q < r1.0.len() + r2.len() { assert(p.pi[q] == r2[q - r1.0.len()]); }
        else { assert(p.pi[q] == r4.0[q - r1.0.len() - r2.len()]); }
    }
}

/// `lemma_p_rem_at`'s congruences and empty equalities (split for rlimit).
proof fn lemma_p_rem_pc(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures
        p_rem(i, a, succ[j].1).pe.len() == 0,
        forall|q: int| 0 <= q < p_rem(i, a, succ[j].1).pc.len() ==> gcong(nu2(e, f, a, s, succ[j].1, t), #[trigger] p_rem(i, a, succ[j].1).pc[q]),
{
    hide(gctx);
    let b = succ[j].1;
    let nn = nu2(e, f, a, s, succ[j].1, t);
    let p = p_rem(i, a, b);
    let r1 = rem_r1(i, a, b);
    let wc = wrap_cong(i, a, b);
    let r4 = rem_and(i, a, b);
    lemma_p_rem_r1(e, f, pc, a, s, i, n, succ, t, j);
    crate::gdom_edge_and::lemma_edge_and(e, f, pc, a, s, i, n, succ, t, j);
    lemma_r3(e, f, pc, a, s, i, n, succ, t, j);
    assert(p.pc == r1.1 + wc + r4.1 && p.pe.len() == 0);
    assert forall|q: int| 0 <= q < p.pc.len() implies gcong(nn, #[trigger] p.pc[q]) by {
        if q < r1.1.len() { assert(p.pc[q] == r1.1[q]); }
        else if q < r1.1.len() + wc.len() { assert(p.pc[q] == wc[q - r1.1.len()]); }
        else { assert(p.pc[q] == r4.1[q - r1.1.len() - wc.len()]); }
    }
}

/// L9.
pub proof fn lemma_p_rem()
    ensures st_p_rem(),
{
    assert forall|e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int|
        #[trigger] gctx(e, f, pc, a, s, i, n, succ, t, j) implies prem_holds(nu2(e, f, a, s, succ[j].1, t), p_rem(i, a, succ[j].1)) by {
        lemma_p_rem_at(e, f, pc, a, s, i, n, succ, t, j);
    }
}

} // verus!
