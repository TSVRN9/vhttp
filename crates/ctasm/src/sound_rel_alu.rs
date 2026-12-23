//! CT-ASM NUM-R1 (docs/design/ct-asm.md §15.4): `rel_alu`'s facts hold. With `sound_rel`, `sound_rel_mem`,
//! `sound_rel_ref` and `sound_rel_acc`, the only place `rel::rel_ok` is revealed (R-A3).
//! - What each step writes (`frame_alu`, `val_alu`): one lemma per semantics family (`lemma_fv_alu`, `lemma_fv_mv`,
//!   `lemma_fv_lea`, `lemma_fv_sh`, `lemma_fv_un`, `lemma_fv_imul`), joined in `lemma_step_alu`.
//! - `lemma_exact`: an affine value `rel_alu::ex` accepts is an integer equation over the representatives.
//! - §15.4 `lemma_rel_gen`, move/arith group: `lemma_rel_gen_arith` (`d = sy*y + sz*z + c`, constants); shift group:
//!   `lemma_rel_gen_shift` (`shr`'s floor bounds, the rewrite's input).
//! - §15.4 `lemma_rel_inc_rewrite`: a fact on `d` rewritten through a self-update holds.
//! - §15.4 `lemma_cong_alu`: the congruences of an affine value, of `and $-2^t` and of a constant hold.
//! - `lemma_rel_alu`: `sound::rel_one` for `rel_alu::alu_cls` (the kept part is `sound_rel_mem::lemma_rel_kill`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{insn_at, succ_at};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{keep_v, kept};
#[cfg(verus_keep_ghost)]
use crate::rel_ops::cong_at;
#[cfg(verus_keep_ghost)]
use crate::rel_ref::uv;
#[cfg(verus_keep_ghost)]
use crate::rel_x::small;
#[cfg(verus_keep_ghost)]
use crate::seed::read64;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, Ctx, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, read_opnd, wmod, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::s1_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::{lemma_cong_at, lemma_rep_num, lemma_seed_rel, lemma_val_eq};
#[cfg(verus_keep_ghost)]
use crate::sound_rel_mem::{lemma_filter_src, lemma_rel_kill, same_at};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_mod_multiples_vanish, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, pow2};
use vstd::prelude::*;

verus! {

// ---- what a step writes ----

/// `i` writes memory nowhere and no register but `wd(i)`.
pub open spec fn frame_alu(i: Instr, s: MState, t: MState) -> bool {
    &&& t.mem == s.mem && t.gpr.len() == 16
    &&& forall|k: int| 0 <= k < 16 && !(wd(i) matches Some(d) && k == gi(d)) ==> #[trigger] t.gpr[k] == s.gpr[k]
}

/// The value `i` writes to `wd(i)`: its affine value, `shr`'s quotient, `and $-2^t`'s low bits.
pub open spec fn val_alu(i: Instr, s: MState, t: MState) -> bool {
    match wd(i) {
        Some(d) => {
            &&& match aff(i) {
                Some(x) => t.gpr[gi(d)] == crate::sem_core::wrap(x.sy * s.gpr[gi(x.y)] + x.sz * s.gpr[gi(x.z)] + x.c),
                None => true,
            }
            &&& match shr_t(i) {
                Some(k) => t.gpr[gi(d)] as int == s.gpr[gi(d)] as int / pow2(k as nat) as int,
                None => true,
            }
            &&& match and_t(i) {
                Some(k) => (t.gpr[gi(d)] as int) % (pow2(k as nat) as int) == 0,
                None => true,
            }
        },
        None => true,
    }
}

/// `x mod 2^64` is `x`.
proof fn lemma_m64(x: u64)
    ensures (x as nat % 0x1_0000_0000_0000_0000nat) as u64 == x, x as int % two64() == x as int,
{
    lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
}

/// `(a & b) mod 2^t` is 0 when `b`'s is.
proof fn lemma_and_low(a: u64, b: u64, t: u8)
    requires 1 <= t <= 6, b as int % pow2(t as nat) as int == 0,
    ensures (a & b) as int % pow2(t as nat) as int == 0,
{
    lemma2_to64();
    if t == 1 {
        assert((a & b) % 2 == 0) by (bit_vector) requires b % 2 == 0;
    } else if t == 2 {
        assert((a & b) % 4 == 0) by (bit_vector) requires b % 4 == 0;
    } else if t == 3 {
        assert((a & b) % 8 == 0) by (bit_vector) requires b % 8 == 0;
    } else if t == 4 {
        assert((a & b) % 16 == 0) by (bit_vector) requires b % 16 == 0;
    } else if t == 5 {
        assert((a & b) % 32 == 0) by (bit_vector) requires b % 32 == 0;
    } else {
        assert((a & b) % 64 == 0) by (bit_vector) requires b % 64 == 0;
    }
}

/// `and $-2^t`'s immediate read at width `w` is a multiple of `2^t`.
proof fn lemma_and_imm(k: i64, w: Width, t: u8)
    requires w == Width::W8 || w == Width::W4, neg_p2(k) == Some(t),
    ensures ((k as int % wmod(w) as int) as u64) as int % pow2(t as nat) as int == 0,
{
    lemma2_to64();
    let e: nat = if w == Width::W8 { 64 } else { 32 };
    assert(wmod(w) == pow2(e));
    let p = pow2(t as nat) as int;
    lemma_pow2_pos(t as nat);
    if t < e { lemma_pow2_strictly_increases(t as nat, e); }
    lemma_mod_sub(k as int, t as nat, e);
    assert(k as int == p * -1 + 0);
    lemma_mod_multiples_vanish(-1, 0, p);
    lemma_small_mod(0, p as nat);
    lemma_mod_bound(k as int, wmod(w) as int);
}

/// `x mod M` keeps `x`'s residue mod `2^t` for `M` a multiple of `2^t`.
proof fn lemma_mod_sub(x: int, t: nat, e: nat)
    requires t <= e,
    ensures (x % pow2(e) as int) % pow2(t) as int == x % pow2(t) as int,
{
    lemma_pow2_adds(t, (e - t) as nat);
    lemma_pow2_pos(t);
    lemma_pow2_pos((e - t) as nat);
    assert(pow2(e) == pow2(t) * pow2((e - t) as nat));
    vstd::arithmetic::div_mod::lemma_mod_mod(x, pow2(t) as int, pow2((e - t) as nat) as int);
}

/// ALU forms: CMP and TEST write nothing; the others write their register destination.
#[verifier::spinoff_prover]
proof fn lemma_fv_alu(i: Instr, u: MState, t: MState)
    requires i is Alu, alu_cls(i), u.gpr.len() == 16, crate::sem_alu::alu_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(crate::sem_alu::alu_flags);
    if let Instr::Alu { op, w, dst, src } = i {
    let m = two64();
    if let Opnd::Reg(d) = dst {
        lemma_gpr_of(d);
        let gd = gi(d);
        lemma_m64(u.gpr[gd]);
        if op != Alu::Cmp && op != Alu::Test {
            if let Opnd::Reg(z) = src {
                if w == Width::W8 && (op == Alu::Add || op == Alu::Sub) {
                    lemma_gpr_of(z);
                    lemma_m64(u.gpr[gi(z)]);
                }
            }
            if let Opnd::Imm(k) = src {
                let x = u.gpr[gd] as int;
                if w == Width::W8 && (op == Alu::Add || op == Alu::Sub) {
                    lemma_mod_bound(k as int, m);
                    lemma_small_mod((k as int % m) as nat, m as nat);
                    if op == Alu::Add {
                        vstd::arithmetic::div_mod::lemma_add_mod_noop_right(x, k as int, m);
                    } else {
                        vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(x, k as int, m);
                    }
                }
                if let Some(tt) = and_t(i) {
                    let mw = wmod(w) as int;
                    let a1 = read_opnd(u, dst, w, u.rip)->Some_0.0;
                    let b1 = read_opnd(u, src, w, u.rip)->Some_0.0;
                    lemma2_to64();
                    lemma_mod_bound(k as int, mw);
                    lemma_and_imm(k, w, tt);
                    lemma_and_low(a1, b1, tt);
                    let r = ((a1 & b1) as nat % wmod(w)) as u64;
                    lemma_mod_sub((a1 & b1) as int, tt as nat, if w == Width::W8 { 64 } else { 32 });
                    if w == Width::W4 {
                        lemma_mod_sub(r as int, tt as nat, 32);
                    }
                }
            }
        }
    }
    }
}

/// MOV, MOVZX/MOVSX: the register destination; a 64-bit register `mov` copies.
#[verifier::spinoff_prover]
proof fn lemma_fv_mv(i: Instr, u: MState, t: MState)
    requires i is Mov || i is Movx, alu_cls(i), u.gpr.len() == 16,
        crate::sem_mov::mov_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(ea);
    hide(crate::sem_core::read_mem);
    match i {
        Instr::Mov { w, dst, src } => {
            match dst { Opnd::Reg(d) => lemma_gpr_of(d), Opnd::RegH(d) => lemma_gpr_of(d), _ => {} }
            if let (Width::W8, Opnd::Reg(_), Opnd::Reg(y)) = (w, dst, src) {
                lemma_gpr_of(y);
                lemma_m64(u.gpr[gi(y)]);
            }
        },
        Instr::Movx { dst, .. } => lemma_gpr_of(dst),
        _ => {},
    }
}

/// LEA: the register destination, the affine address.
#[verifier::spinoff_prover]
proof fn lemma_fv_lea(i: Instr, u: MState, t: MState)
    requires i is Lea, u.gpr.len() == 16, crate::sem_mov::mov_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(crate::sem_core::read_mem);
    hide(crate::sem_core::read_opnd);
    if let Instr::Lea { w, dst, m } = i {
        lemma_gpr_of(dst);
        if w == Width::W8 && !m.rip {
            let sc = m.scale as int;
            let c = m.disp as int;
            match (m.base, m.index) {
                (Some(b), Some(x)) => {
                    lemma_gpr_of(b);
                    lemma_gpr_of(x);
                    let (vb, vx) = (u.gpr[gi(b)] as int, u.gpr[gi(x)] as int);
                    if b == x {
                        assert(vb + vb * sc + c == (1 + sc) * vb + 0 * vb + c) by (nonlinear_arith);
                    } else {
                        assert(vb + vx * sc + c == 1 * vb + sc * vx + c) by (nonlinear_arith);
                    }
                },
                (Some(b), None) => lemma_gpr_of(b),
                (None, Some(x)) => {
                    lemma_gpr_of(x);
                    let vx = u.gpr[gi(x)] as int;
                    assert(0 + vx * sc + c == sc * vx + 0 * vx + c) by (nonlinear_arith);
                },
                (None, None) => {},
            }
        }
    }
}

/// A shift of a register: the register updated with `shift_val`, memory unchanged.
#[verifier::spinoff_prover]
proof fn lemma_sh_shape(c: Ctx, op: Shift, w: Width, d: Gpr, count: Count, u: MState, t: MState)
    requires crate::sem_shift::exec_shift(c, Instr::Sh { op, w, dst: Opnd::Reg(d), count }, u) matches Some((t2, _)) && t2 == t,
    ensures t.mem == u.mem,
        t.gpr == u.gpr.update(gi(d), crate::sem_core::merge_gpr(u.gpr[gi(d)], w, crate::sem_core::shift_val(op, w,
            (u.gpr[gi(d)] as nat % wmod(w)) as u64, crate::sem_shift::count_val(u, count), u.flags.cf == Some(true)))),
{
    hide(crate::sem_core::shift_val);
    hide(crate::sem_core::flags_shift);
    hide(crate::sem_core::merge_gpr);
}

/// SHL and SHR by an immediate: `2^t*v` mod 2^64 and `v / 2^t`.
#[verifier::spinoff_prover]
proof fn lemma_fv_sh(c: Ctx, i: Instr, u: MState, t: MState)
    requires i is Sh, alu_cls(i), u.gpr.len() == 16, crate::sem_shift::exec_shift(c, i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(crate::sem_shift::exec_shift);
    hide(crate::sem_core::rcl_ext);
    hide(crate::sem_core::sx);
    if let Instr::Sh { op, w, dst: Opnd::Reg(d), count } = i {
        lemma_gpr_of(d);
        lemma_sh_shape(c, op, w, d, count, u, t);
        lemma_m64(u.gpr[gi(d)]);
        if w == Width::W8 {
            if let Some(k) = cnt16(count) {
                lemma2_to64();
                if k < 16 { lemma_pow2_strictly_increases(k as nat, 16); }
                assert(crate::sem_shift::count_val(u, count) % 64 == k as nat);
                let x = u.gpr[gi(d)] as int;
                let p = pow2(k as nat) as int;
                assert(x * p == (p as i64) * x + 0 * x + 0) by (nonlinear_arith) requires 0 < p <= 0x1_0000;
            }
        }
    }
}

/// `p mod 2^64` of the 64-bit signed product is `k*y` mod 2^64.
proof fn lemma_imul64(y: u64, k: i64)
    ensures (crate::sem_core::sx(Width::W8, y as nat) * crate::sem_core::sx(Width::W8, ((k as int % two64()) as u64) as nat)) % two64()
        == (k * y) % two64(),
{
    let m = two64();
    lemma_m64(y);
    lemma_mod_bound(k as int, m);
    let kv = (k as int % m) as u64;
    lemma_m64(kv);
    let ya = crate::sem_core::sx(Width::W8, y as nat);
    let ka = crate::sem_core::sx(Width::W8, kv as nat);
    let e1: int = if ya == y as int { 0 } else { 1 };
    let e2: int = if ka == kv as int { 0 } else { 1 };
    assert(ya == m * (-e1) + y);
    assert(ka == m * (-e2) + kv);
    lemma_mod_multiples_vanish(-e1, y as int, m);
    lemma_mod_multiples_vanish(-e2, kv as int, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(k as int, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_general(ya, ka, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_general(y as int, k as int, m);
    assert(y * k == k * y) by (nonlinear_arith);
}

/// Unary forms: the register destination; INC/DEC add 1 and -1, NEG negates.
#[verifier::spinoff_prover]
proof fn lemma_fv_un(c: Ctx, i: Instr, u: MState, t: MState)
    requires i is Un, alu_cls(i), u.gpr.len() == 16, crate::sem_arith::exec_arith(c, i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(crate::sem_core::flags_add);
    hide(crate::sem_core::flags_sub);
    hide(crate::sem_arith::bsw);
    let m = two64();
    if let Instr::Un { op, w, dst: Opnd::Reg(d) } = i {
        lemma_gpr_of(d);
        lemma_m64(u.gpr[gi(d)]);
        if w == Width::W8 && op == Unary::Dec {
            let x = u.gpr[gi(d)] as int;
            lemma_mod_multiples_vanish(1, x - 1, m);
        }
        if w == Width::W8 && op == Unary::Neg {
            lemma_mod_multiples_vanish(1, -(u.gpr[gi(d)] as int), m);
        }
    }
}

/// IMUL: the register destination; `imul $k` multiplies.
#[verifier::spinoff_prover]
proof fn lemma_fv_imul(c: Ctx, i: Instr, u: MState, t: MState)
    requires i is Imul, alu_cls(i), u.gpr.len() == 16, crate::sem_arith::exec_arith(c, i, u) matches Some((t2, _)) && t2 == t,
    ensures frame_alu(i, u, t), val_alu(i, u, t),
{
    hide(crate::sem_arith::mul_flags);
    if let Instr::Imul { w, dst, src, imm } = i {
        lemma_gpr_of(dst);
        if let (Width::W8, Opnd::Reg(y), Some(k)) = (w, src, imm) {
            lemma_gpr_of(y);
            lemma_m64(u.gpr[gi(y)]);
            lemma_imul64(u.gpr[gi(y)], k);
            let yv = u.gpr[gi(y)] as int;
            assert(k * yv == k * yv + 0 * yv + 0);
        }
    }
}

/// A step of `alu_cls(i)` is its semantics family's on the fetched state.
#[verifier::spinoff_prover]
pub proof fn lemma_exec_alu(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), alu_cls(i),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures crate::sem::exec_instr(ctx_of(e.img, e.seed, f.b), i, s1_alu_mov(s, n)) matches Some((t2, _)) && t2 == t,
{
    hide(crate::sem::exec_instr);
    hide(crate::sem::data_operands);
    assert(moved(i, f.b) == i);
    assert(decoded(s) == Some((i, n)));
}

/// What a step of `alu_cls(i)` writes.
#[verifier::spinoff_prover]
pub proof fn lemma_step_alu(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), alu_cls(i), s.gpr.len() == 16,
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t,
    ensures frame_alu(i, s, t), val_alu(i, s, t),
{
    hide(step);
    hide(at_pc);
    hide(crate::sem_alu::alu_exec);
    hide(crate::sem_mov::mov_exec);
    hide(crate::sem_shift::exec_shift);
    hide(crate::sem_arith::exec_arith);
    hide(frame_alu);
    hide(val_alu);
    let c = ctx_of(e.img, e.seed, f.b);
    let u = s1_alu_mov(s, n);
    lemma_exec_alu(e, f, pc, s, i, n, t);
    match i {
        Instr::Alu { .. } => lemma_fv_alu(i, u, t),
        Instr::Mov { .. } | Instr::Movx { .. } => lemma_fv_mv(i, u, t),
        Instr::Lea { .. } => lemma_fv_lea(i, u, t),
        Instr::Sh { .. } => lemma_fv_sh(c, i, u, t),
        Instr::Un { .. } => lemma_fv_un(c, i, u, t),
        _ => lemma_fv_imul(c, i, u, t),
    }
    reveal(frame_alu);
    reveal(val_alu);
}

// ---- representatives ----

/// The base a representative leaves out: a pointer's region base, else 0.
pub open spec fn bs(f: Frame, v: AbsVal) -> int { match v.kind { Kind::Ptr(r) => base(f, r), _ => 0 } }

/// A `plain` value's representative is `x - base` mod 2^64, in `[lo, lo + 2^64)`.
proof fn lemma_rep_lo(f: Frame, v: AbsVal, x: u64) -> (k: int)
    requires plain(v),
    ensures v.range.lo <= rep(f, v, x) < v.range.lo + two64(), rep(f, v, x) == x - bs(f, v) + two64() * k,
{
    let m = two64();
    let z = x - bs(f, v) - v.range.lo;
    lemma_fundamental_div_mod(z, m);
    lemma_mod_bound(z, m);
    -(z / m)
}

/// A `plain`, `narrow` value `v` describes has its representative in its window.
proof fn lemma_rep_in(f: Frame, v: AbsVal, x: u64)
    requires plain(v), narrow(v), val_ok(f, v, x),
    ensures v.range.lo <= rep(f, v, x) <= v.range.hi,
{
    let m = two64();
    match v.kind {
        Kind::Num => {
            lemma_rep_num(f, v, v, x);
            crate::sound_val::lemma_win_val(f, v, x);
        },
        Kind::Ptr(r) => {
            let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
            let p = base(f, r) + o;
            lemma_fundamental_div_mod(p, m);
            let q = p / m;
            assert(x as int == p % m);
            assert(x as int - base(f, r) - v.range.lo == m * (-q) + (o - v.range.lo));
            lemma_mod_multiples_vanish(-q, o - v.range.lo, m);
            lemma_small_mod((o - v.range.lo) as nat, m as nat);
        },
        _ => {},
    }
}

/// `ex1`: the destination's window is the source's moved by `c`, so the representative moves by `c`.
proof fn lemma_ex1(f: Frame, vd: AbsVal, vy: AbsVal, c: int, xd: u64, xy: u64)
    requires vd.kind == vy.kind, vd.kind is Num || vd.kind is Ptr, vd.range.lo == vy.range.lo + c,
        xd == crate::sem_core::wrap(xy + c),
    ensures rep(f, vd, xd) == rep(f, vy, xy) + c,
{
    let m = two64();
    let bb: int = match vd.kind { Kind::Ptr(r) => base(f, r), _ => 0 };
    let z = xy + c;
    lemma_fundamental_div_mod(z, m);
    lemma_mod_bound(z, m);
    assert(xd as int == z % m);
    assert(xd - bb - vd.range.lo == m * (-(z / m)) + (xy - bb - vy.range.lo));
    lemma_mod_multiples_vanish(-(z / m), xy - bb - vy.range.lo, m);
}

/// The window arithmetic of `ex2`, over the integers.
proof fn lemma_lin_eq(m: int, sy: int, sz: int, c: int, ry: int, rz: int, rd: int, xy: int, xz: int, xd: int, by: int, bz: int,
    bd: int, ky: int, kz: int, kd: int, q: int, lo: int)
    requires m > 0, sy * ry == sy * (xy - by + m * ky), sz * rz == sz * (xz - bz + m * kz), rd == xd - bd + m * kd,
        sy * xy + sz * xz + c == m * q + xd, sy * by + sz * bz == bd, lo <= rd < lo + m, lo <= sy * ry + sz * rz + c < lo + m,
    ensures rd == sy * ry + sz * rz + c,
{
    let k = q + sy * ky + sz * kz - kd;
    assert(sy * ry + sz * rz + c - rd == m * k) by (nonlinear_arith)
        requires sy * ry == sy * (xy - by + m * ky), sz * rz == sz * (xz - bz + m * kz), rd == xd - bd + m * kd,
            sy * xy + sz * xz + c == m * q + xd, sy * by + sz * bz == bd, k == q + sy * ky + sz * kz - kd;
    assert(k == 0) by (nonlinear_arith) requires m > 0, -m < m * k < m;
}

/// `s*r` lies in `[lin_lo, lin_hi]` for `r` in the window.
proof fn lemma_lin_bnd(s: i64, v: AbsVal, r: int)
    requires v.range.lo <= r <= v.range.hi,
    ensures lin_lo(s, v) <= s * r <= lin_hi(s, v),
{
    let (lo, hi) = (v.range.lo as int, v.range.hi as int);
    if s >= 0 {
        assert(s * lo <= s * r <= s * hi) by (nonlinear_arith) requires s >= 0, lo <= r <= hi;
    } else {
        assert(s * hi <= s * r <= s * lo) by (nonlinear_arith) requires s < 0, lo <= r <= hi;
    }
}

/// The bases cancel.
proof fn lemma_bal(f: Frame, vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal)
    requires bal(vd, x, vy, vz),
    ensures x.sy * bs(f, vy) + x.sz * bs(f, vz) == bs(f, vd),
{
    let (by, bz, bd) = (bs(f, vy), bs(f, vz), bs(f, vd));
    let (sy, sz) = (x.sy as int, x.sz as int);
    let py = sy != 0 && vy.kind is Ptr;
    let pz = sz != 0 && vz.kind is Ptr;
    assert(!py ==> sy * by == 0) by (nonlinear_arith) requires !py ==> (sy == 0 || by == 0);
    assert(!pz ==> sz * bz == 0) by (nonlinear_arith) requires !pz ==> (sz == 0 || bz == 0);
    if !(vd.kind is Ptr) && sy + sz == 0 && py && vz.kind == vy.kind {
        assert(sy * by + sz * bz == 0) by (nonlinear_arith) requires sy + sz == 0, by == bz;
    } else if vd.kind is Ptr && sy == 1 && vy.kind == vd.kind && !pz {
        assert(sy * by == bd);
    } else if vd.kind is Ptr && sz == 1 && vz.kind == vd.kind && !py {
        assert(sz * bz == bd);
    }
}

/// `ex2`: the sources' windows place the value in the destination's window, and the bases cancel.
#[verifier::spinoff_prover]
pub proof fn lemma_ex2(f: Frame, vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal, xd: u64, xy: u64, xz: u64)
    requires ex2(vd, x, vy, vz), val_ok(f, vy, xy), val_ok(f, vz, xz),
        xd == crate::sem_core::wrap(x.sy * xy + x.sz * xz + x.c),
    ensures rep(f, vd, xd) == x.sy * rep(f, vy, xy) + x.sz * rep(f, vz, xz) + x.c,
{
    let (ry, rz) = (rep(f, vy, xy), rep(f, vz, xz));
    if x.sy != 0 {
        lemma_rep_in(f, vy, xy);
        lemma_lin_bnd(x.sy, vy, ry);
    } else {
        assert(x.sy * ry == 0) by (nonlinear_arith) requires x.sy == 0;
    }
    if x.sz != 0 {
        lemma_rep_in(f, vz, xz);
        lemma_lin_bnd(x.sz, vz, rz);
    } else {
        assert(x.sz * rz == 0) by (nonlinear_arith) requires x.sz == 0;
    }
    lemma_ex2_in(f, vd, x, vy, vz, xd, xy, xz);
}

/// `ex2`'s structure with the affine value of the representatives in `vd`'s window (by windows or by facts).
pub proof fn lemma_ex2_in(f: Frame, vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal, xd: u64, xy: u64, xz: u64)
    requires ex2s(vd, x, vy, vz), val_ok(f, vy, xy), val_ok(f, vz, xz),
        xd == crate::sem_core::wrap(x.sy * xy + x.sz * xz + x.c),
        vd.range.lo <= x.sy * rep(f, vy, xy) + x.sz * rep(f, vz, xz) + x.c < vd.range.lo + two64(),
    ensures rep(f, vd, xd) == x.sy * rep(f, vy, xy) + x.sz * rep(f, vz, xz) + x.c,
{
    let m = two64();
    let (ry, rz) = (rep(f, vy, xy), rep(f, vz, xz));
    let kd = lemma_rep_lo(f, vd, xd);
    let ky = if x.sy != 0 { lemma_rep_lo(f, vy, xy) } else { 0 };
    let kz = if x.sz != 0 { lemma_rep_lo(f, vz, xz) } else { 0 };
    let (sy, sz) = (x.sy as int, x.sz as int);
    if sy == 0 { assert(sy * ry == 0 && sy * (xy - bs(f, vy) + m * ky) == 0) by (nonlinear_arith) requires sy == 0; }
    if sz == 0 { assert(sz * rz == 0 && sz * (xz - bs(f, vz) + m * kz) == 0) by (nonlinear_arith) requires sz == 0; }
    let v = x.sy * xy + x.sz * xz + x.c;
    lemma_fundamental_div_mod(v, m);
    lemma_mod_bound(v, m);
    lemma_bal(f, vd, x, vy, vz);
    lemma_lin_eq(m, x.sy as int, x.sz as int, x.c as int, ry, rz, rep(f, vd, xd), xy as int, xz as int, xd as int, bs(f, vy), bs(f, vz),
        bs(f, vd), ky, kz, kd, v / m, vd.range.lo as int);
}

/// A fact `has_f` finds holds of the representatives.
proof fn lemma_has_f(e: Env, f: Frame, a: AbsSt, s: MState, g: Fact)
    requires rel_ok(e, f, a, s), has_f(a, g),
    ensures holds(nu(e, f, a, s), g),
{
    reveal(rel_ok);
    let k = choose|k: int| 0 <= k < a.rel.facts.len() && #[trigger] a.rel.facts[k].t0 == g.t0 && a.rel.facts[k].t1 == g.t1
        && a.rel.facts[k].t2 == g.t2 && a.rel.facts[k].c >= g.c;
    assert(holds(nu(e, f, a, s), a.rel.facts[k]));
}

/// L5 by entailment (§16): `exr`'s affine write is an integer equation over the representatives.
pub proof fn lemma_exr(e: Env, f: Frame, a: AbsSt, s: MState, b: AbsSt, t: MState, d: Gpr, x: Aff)
    requires exr(a, b, d, x), rel_ok(e, f, a, s),
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]),
        t.gpr[gi(d)] == crate::sem_core::wrap(x.sy * s.gpr[gi(x.y)] + x.sz * s.gpr[gi(x.z)] + x.c),
    ensures rep(f, b.gpr[gi(d)], t.gpr[gi(d)]) == x.sy * nu(e, f, a, s)(Var::G(x.y)) + x.sz * nu(e, f, a, s)(Var::G(x.z)) + x.c,
{
    lemma_gpr_of(x.y);
    lemma_gpr_of(x.z);
    let (vd, vy, vz) = (b.gpr[gi(d)], a.gpr[gi(x.y)], a.gpr[gi(x.z)]);
    let (xy, xz) = (s.gpr[gi(x.y)], s.gpr[gi(x.z)]);
    let (ry, rz) = (rep(f, vy, xy), rep(f, vz, xz));
    let n = nu(e, f, a, s);
    assert(n(Var::G(x.y)) == ry && n(Var::G(x.z)) == rz);
    let lo = vd.range.lo as int;
    let (sy, sz) = (x.sy as int, x.sz as int);
    if x.sy != 0 {
        lemma_rep_in(f, vy, xy);
        lemma_lin_bnd(x.sy, vy, ry);
    } else {
        assert(sy * ry == 0) by (nonlinear_arith) requires sy == 0;
    }
    if x.sz != 0 {
        lemma_rep_in(f, vz, xz);
        lemma_lin_bnd(x.sz, vz, rz);
    } else {
        assert(sz * rz == 0) by (nonlinear_arith) requires sz == 0;
    }
    let ly = if x.sy == 0 { 0 } else { lin_lo(x.sy, vy) };
    let lz = if x.sz == 0 { 0 } else { lin_lo(x.sz, vz) };
    let hy = if x.sy == 0 { 0 } else { lin_hi(x.sy, vy) };
    let hz = if x.sz == 0 { 0 } else { lin_hi(x.sz, vz) };
    assert(ly <= sy * ry <= hy && lz <= sz * rz <= hz);
    let v = sy * ry + sz * rz + x.c;
    if has_f(a, lo_fact(x, lo)) {
        let g = lo_fact(x, lo);
        lemma_has_f(e, f, a, s, g);
        assert(g.t0.a as int == -sy && g.t1.a as int == -sz && g.t2.a as int == 0 && g.c as int == lo - x.c);
        assert(lin(n, g) == -sy * ry + -sz * rz + 0 * ry);
        assert(lo <= v) by (nonlinear_arith) requires -sy * ry + -sz * rz + 0 * ry + (lo - x.c) <= 0, v == sy * ry + sz * rz + x.c;
    } else {
        assert(lo <= ly + lz + x.c);
    }
    if has_f(a, hi_fact(x, lo)) {
        let g = hi_fact(x, lo);
        lemma_has_f(e, f, a, s, g);
        assert(g.t0.a as int == sy && g.t1.a as int == sz && g.t2.a as int == 0 && g.c as int == x.c - lo - two64() + 1);
        assert(lin(n, g) == sy * ry + sz * rz + 0 * ry);
        assert(v < lo + two64()) by (nonlinear_arith)
            requires sy * ry + sz * rz + 0 * ry + (x.c - lo - two64() + 1) <= 0, v == sy * ry + sz * rz + x.c;
    } else {
        assert(hy + hz + x.c < lo + two64());
    }
    lemma_ex2_in(f, vd, x, vy, vz, t.gpr[gi(d)], xy, xz);
}

/// An affine value `ex` accepts is an integer equation over the representatives.
pub proof fn lemma_exact(f: Frame, vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal, xd: u64, xy: u64, xz: u64)
    requires ex1(vd, x, vy) || ex2(vd, x, vy, vz), val_ok(f, vy, xy), val_ok(f, vz, xz),
        xd == crate::sem_core::wrap(x.sy * xy + x.sz * xz + x.c),
    ensures rep(f, vd, xd) == x.sy * rep(f, vy, xy) + x.sz * rep(f, vz, xz) + x.c,
{
    if ex1(vd, x, vy) {
        assert(x.sy * xy + x.sz * xz + x.c == xy + x.c);
        lemma_ex1(f, vd, vy, x.c as int, xd, xy);
        assert(x.sy * rep(f, vy, xy) + x.sz * rep(f, vz, xz) == rep(f, vy, xy));
    } else {
        lemma_ex2(f, vd, x, vy, vz, xd, xy, xz);
    }
}

/// A value `uv` describes is its representative.
pub proof fn lemma_uv_rep(f: Frame, v: AbsVal, x: u64)
    requires uv(v), val_ok(f, v, x),
    ensures rep(f, v, x) == x as int,
{
    lemma_small_mod((x as int - v.range.lo) as nat, two64() as nat);
}

// ---- the rewrite (§15.4 `lemma_rel_inc_rewrite`) ----

/// The rewrite over the integers, `d`'s term first.
proof fn lemma_rw_core(a0: int, a1: int, a2: int, x0: int, x1: int, x2: int, y0: int, y1: int, y2: int, c: int, ms: int, p: int,
    ql: int, qh: int)
    requires ms > 0, a0 != 0, a0 * x0 + a1 * x1 + a2 * x2 + c <= 0, a1 * x1 == a1 * y1, a2 * x2 == a2 * y2,
        ms * x0 >= p * y0 + ql, ms * x0 <= p * y0 + qh,
    ensures (a0 * p) * y0 + (a1 * ms) * y1 + (a2 * ms) * y2 + (ms * c + a0 * (if a0 > 0 { ql } else { qh })) <= 0,
{
    let q = if a0 > 0 { ql } else { qh };
    let l = a0 * x0 + a1 * x1 + a2 * x2 + c;
    assert(ms * l <= 0) by (nonlinear_arith) requires ms > 0, l <= 0;
    if a0 > 0 {
        assert(a0 * (p * y0 + q) <= a0 * (ms * x0)) by (nonlinear_arith) requires a0 > 0, p * y0 + q <= ms * x0;
    } else {
        assert(a0 * (p * y0 + q) <= a0 * (ms * x0)) by (nonlinear_arith) requires a0 < 0, p * y0 + q >= ms * x0;
    }
    assert((a1 * ms) * y1 == ms * (a1 * x1)) by (nonlinear_arith) requires a1 * x1 == a1 * y1;
    assert((a2 * ms) * y2 == ms * (a2 * x2)) by (nonlinear_arith) requires a2 * x2 == a2 * y2;
    assert((a0 * p) * y0 + a0 * q == a0 * (p * y0 + q)) by (nonlinear_arith);
    assert(ms * l == ms * (a0 * x0) + ms * (a1 * x1) + ms * (a2 * x2) + ms * c) by (nonlinear_arith) requires l == a0 * x0 + a1 * x1 + a2 * x2 + c;
    assert(ms * (a0 * x0) == a0 * (ms * x0)) by (nonlinear_arith);
}

/// §15.4 `lemma_rel_inc_rewrite`: a fact on `d` rewritten through a self-update `u` holds after it, when `u` relates
/// `d`'s old and new values and the fact's other variables keep theirs.
pub proof fn lemma_rel_inc_rewrite(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, g: Fact, d: Gpr, u: Upd)
    requires holds(na, g), rw(g, d, u) is Some,
        g.t0.a == 0 || on(g.t0, d) || na(g.t0.v) == nb(g.t0.v), g.t1.a == 0 || on(g.t1, d) || na(g.t1.v) == nb(g.t1.v),
        g.t2.a == 0 || on(g.t2, d) || na(g.t2.v) == nb(g.t2.v),
        u.ms * na(Var::G(d)) >= u.p * nb(Var::G(d)) + u.ql, u.ms * na(Var::G(d)) <= u.p * nb(Var::G(d)) + u.qh,
    ensures holds(nb, rw(g, d, u)->Some_0),
{
    let h = rw(g, d, u)->Some_0;
    let (a0, a1, a2) = (g.t0.a as int, g.t1.a as int, g.t2.a as int);
    let (x0, x1, x2) = (na(g.t0.v), na(g.t1.v), na(g.t2.v));
    let (y0, y1, y2) = (nb(g.t0.v), nb(g.t1.v), nb(g.t2.v));
    let (ms, p, ql, qh) = (u.ms as int, u.p as int, u.ql as int, u.qh as int);
    if a0 == 0 { assert(a0 * x0 == a0 * y0); }
    if a1 == 0 { assert(a1 * x1 == a1 * y1); }
    if a2 == 0 { assert(a2 * x2 == a2 * y2); }
    assert(h.t0.v == g.t0.v && h.t1.v == g.t1.v && h.t2.v == g.t2.v);
    assert(h.t0.a as int == rw_a(g.t0, d, u) && h.t1.a as int == rw_a(g.t1, d, u) && h.t2.a as int == rw_a(g.t2, d, u));
    let (q, ak, gc) = (if ad(g, d) > 0 { ql } else { qh }, ad(g, d), g.c as int);
    assert(-0x40_0000_0000_0000_0000_0000 < ms * gc < 0x40_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires 0 < ms <= 0x1_0000, -0x40_0000_0000_0000_0000 < gc < 0x40_0000_0000_0000_0000;
    assert(-0x2_0000_0000_0000_0000_0000_0000 <= ak * q <= 0x2_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires -0x1_0000 <= ak <= 0x1_0000, -0x1_0000_0000_0000_0000_0000 < q < 0x1_0000_0000_0000_0000_0000;
    assert(h.c as int == ms * g.c + ad(g, d) * (if ad(g, d) > 0 { ql } else { qh }));
    assert(lin(nb, h) == h.t0.a as int * y0 + h.t1.a as int * y1 + h.t2.a as int * y2);
    if on(g.t0, d) {
        lemma_rw_core(a0, a1, a2, x0, x1, x2, y0, y1, y2, g.c as int, ms, p, ql, qh);
    } else if on(g.t1, d) {
        lemma_rw_core(a1, a0, a2, x1, x0, x2, y1, y0, y2, g.c as int, ms, p, ql, qh);
    } else {
        lemma_rw_core(a2, a0, a1, x2, x0, x1, y2, y0, y1, g.c as int, ms, p, ql, qh);
    }
}

// ---- generators (§15.4 `lemma_rel_gen`, move/arith and shift groups) ----

/// Move/arith group: `d = sy*y + sz*z + c` holds where `d`'s value is the sum and each used source's value is the
/// same before and after.
pub proof fn lemma_rel_gen_arith(nb: spec_fn(Var) -> int, d: Gpr, x: Aff, yv: int, zv: int)
    requires small(x.sy), small(x.sz), cbound(x.c), nb(Var::G(d)) == x.sy * yv + x.sz * zv + x.c,
        x.sy * yv == x.sy * nb(Var::G(x.y)), x.sz * zv == x.sz * nb(Var::G(x.z)),
    ensures forall|j: int| 0 <= j < eq_aff(d, x).len() ==> holds(nb, #[trigger] eq_aff(d, x)[j]),
{
    let (g0, g1) = (eq_aff(d, x)[0], eq_aff(d, x)[1]);
    let (dv, y1, z1) = (nb(Var::G(d)), nb(Var::G(x.y)), nb(Var::G(x.z)));
    let (sy, sz) = (x.sy as int, x.sz as int);
    assert(g0.t1.a as int == -sy && g0.t2.a as int == -sz && g0.c as int == -x.c);
    assert(1 * dv + (-sy) * y1 + (-sz) * z1 + (-x.c) == 0) by (nonlinear_arith)
        requires dv == sy * yv + sz * zv + x.c, sy * yv == sy * y1, sz * zv == sz * z1;
    assert((-1) * dv + sy * y1 + sz * z1 + x.c == 0) by (nonlinear_arith)
        requires dv == sy * yv + sz * zv + x.c, sy * yv == sy * y1, sz * zv == sz * z1;
    assert(holds(nb, g0));
    assert(holds(nb, g1));
}

/// Move/arith group: a constant window's facts `d = c`.
pub proof fn lemma_rel_gen_const(f: Frame, nb: spec_fn(Var) -> int, d: Gpr, v: AbsVal, xt: u64)
    requires cst_v(v), val_ok(f, v, xt), nb(Var::G(d)) == rep(f, v, xt),
    ensures nb(Var::G(d)) == v.range.lo,
{
    lemma_rep_num(f, v, v, xt);
    crate::sound_val::lemma_win_val(f, v, xt);
}

/// Shift group: `shr $t` on unsigned values relates `d`'s old value `o` and new value `n` by `n*2^t <= o <=
/// n*2^t + 2^t - 1`, the rewrite's input (`ms = 1`, `p = 2^t`).
pub proof fn lemma_rel_gen_shift(f: Frame, va: AbsVal, vb: AbsVal, xs: u64, xt: u64, k: u8)
    requires uv(va), uv(vb), val_ok(f, va, xs), val_ok(f, vb, xt), 1 <= k <= 16, xt as int == xs as int / pow2(k as nat) as int,
    ensures
        rep(f, va, xs) >= pow2(k as nat) * rep(f, vb, xt),
        rep(f, va, xs) <= pow2(k as nat) * rep(f, vb, xt) + pow2(k as nat) - 1,
{
    lemma_uv_rep(f, va, xs);
    lemma_uv_rep(f, vb, xt);
    lemma2_to64();
    if k < 16 { lemma_pow2_strictly_increases(k as nat, 16); }
    let p = pow2(k as nat) as int;
    lemma_fundamental_div_mod(xs as int, p);
    lemma_mod_bound(xs as int, p);
}

// ---- congruences (§15.4 `lemma_cong_alu`) ----

/// `x == 2^t1 * q` and `t2 <= t1` give `x % 2^t2 == 0`.
proof fn lemma_dvd(x: int, t1: nat, t2: nat, q: int)
    requires t2 <= t1, x == pow2(t1) * q,
    ensures x % pow2(t2) as int == 0,
{
    lemma_pow2_adds(t2, (t1 - t2) as nat);
    lemma_pow2_pos(t2);
    let w = pow2((t1 - t2) as nat) * q;
    assert(x == pow2(t2) * w) by (nonlinear_arith) requires x == pow2(t1) * q, pow2(t1) == pow2(t2) * pow2((t1 - t2) as nat), w == pow2((t1 - t2) as nat) * q;
    lemma_mod_multiples_vanish(w, 0, pow2(t2) as int);
    lemma_small_mod(0, pow2(t2));
}

/// `2^tz6(s)` divides `s`.
proof fn lemma_tz6(s: int) -> (w: int)
    ensures s == pow2(tz6(s)) * w,
{
    lemma2_to64();
    let n = iabs(s);
    let p = pow2(tz6(s)) as int;
    if n % 64 == 0 { assert(p == 64); } else if n % 32 == 0 { assert(p == 32); } else if n % 16 == 0 { assert(p == 16); }
    else if n % 8 == 0 { assert(p == 8); } else if n % 4 == 0 { assert(p == 4); } else if n % 2 == 0 { assert(p == 2); }
    else { assert(p == 1); }
    assert(n % p == 0) by {
        if p == 1 { lemma_mod_bound(n, 1); }
    }
    lemma_fundamental_div_mod(n, p);
    let q = n / p;
    assert(n == p * q);
    if s < 0 {
        assert(s == p * (-q)) by (nonlinear_arith) requires n == p * q, n == -s;
        -q
    } else {
        q
    }
}

/// A term `s*y`, `y` with the congruences `cs` of its value `yv`: `s*yv ≡ ct(..).1 (mod 2^ct(..).0)`.
proof fn lemma_ct(cs: Seq<Cong>, s: i64, y: Gpr, yv: int)
    requires forall|k: int| 0 <= k < cs.len() && cs[k].v == Var::G(y) ==> yv % pow2(#[trigger] cs[k].t as nat) as int == cs[k].r as int,
    ensures (s * yv - ct(cs, s, y).1) % pow2(ct(cs, s, y).0) as int == 0, ct(cs, s, y).0 <= 6,
{
    let u = tz6(s as int);
    let w = lemma_tz6(s as int);
    match cong_at(cs, Var::G(y)) {
        Some(c) => if c.t <= 6 {
            let k = lemma_cong_at(cs, Var::G(y));
            let pt = pow2(c.t as nat) as int;
            lemma_pow2_pos(c.t as nat);
            lemma_fundamental_div_mod(yv, pt);
            let q = yv / pt;
            lemma_pow2_adds(c.t as nat, u);
            assert(s * yv - s * c.r == pow2((c.t + u) as nat) * (w * q)) by (nonlinear_arith)
                requires s == pow2(u) * w, yv == pt * q + c.r, pow2((c.t + u) as nat) == pt * pow2(u);
            lemma_dvd(s * yv - s * c.r, (c.t + u) as nat, min6((c.t + u) as nat), w * q);
        } else {
            assert(s * yv - 0 == pow2(u) * (w * yv)) by (nonlinear_arith) requires s == pow2(u) * w;
            lemma_dvd(s * yv, u, u, w * yv);
        },
        None => {
            assert(s * yv - 0 == pow2(u) * (w * yv)) by (nonlinear_arith) requires s == pow2(u) * w;
            lemma_dvd(s * yv, u, u, w * yv);
        },
    }
}

/// `2^t1 | x`, `2^t2 | y` and `t <= t1, t2` give `2^t | x + y`.
proof fn lemma_sum_dvd(x: int, y: int, t1: nat, t2: nat, t: nat)
    requires t <= t1, t <= t2, x % pow2(t1) as int == 0, y % pow2(t2) as int == 0,
    ensures (x + y) % pow2(t) as int == 0,
{
    lemma_pow2_pos(t1);
    lemma_pow2_pos(t2);
    lemma_fundamental_div_mod(x, pow2(t1) as int);
    lemma_fundamental_div_mod(y, pow2(t2) as int);
    let (q1, q2) = (x / pow2(t1) as int, y / pow2(t2) as int);
    lemma_pow2_adds(t, (t1 - t) as nat);
    lemma_pow2_adds(t, (t2 - t) as nat);
    let w = pow2((t1 - t) as nat) * q1 + pow2((t2 - t) as nat) * q2;
    assert(x + y == pow2(t) * w) by (nonlinear_arith)
        requires x == pow2(t1) * q1, y == pow2(t2) * q2, pow2(t1) == pow2(t) * pow2((t1 - t) as nat),
            pow2(t2) == pow2(t) * pow2((t2 - t) as nat), w == pow2((t1 - t) as nat) * q1 + pow2((t2 - t) as nat) * q2;
    lemma_dvd(x + y, t, t, w);
}

/// §15.4 `lemma_cong_alu`, affine values: `d = sy*y + sz*z + c` with the sources' congruences gives `aff_cong`.
pub proof fn lemma_cong_alu(cs: Seq<Cong>, nb: spec_fn(Var) -> int, d: Gpr, x: Aff, yv: int, zv: int)
    requires nb(Var::G(d)) == x.sy * yv + x.sz * zv + x.c,
        forall|k: int| 0 <= k < cs.len() && cs[k].v == Var::G(x.y) ==> yv % pow2(#[trigger] cs[k].t as nat) as int == cs[k].r as int,
        forall|k: int| 0 <= k < cs.len() && cs[k].v == Var::G(x.z) ==> zv % pow2(#[trigger] cs[k].t as nat) as int == cs[k].r as int,
    ensures forall|j: int| 0 <= j < aff_cong(cs, d, x).len() ==> cong_holds(nb, #[trigger] aff_cong(cs, d, x)[j]),
{
    let (ty, ry) = ct(cs, x.sy, x.y);
    let (tz, rz) = ct(cs, x.sz, x.z);
    let t = if ty < tz { ty } else { tz };
    lemma_ct(cs, x.sy, x.y, yv);
    lemma_ct(cs, x.sz, x.z, zv);
    if t > 0 {
        let dv = nb(Var::G(d));
        lemma_sum_dvd(x.sy * yv - ry, x.sz * zv - rz, ty, tz, t);
        let p = pow2(t) as int;
        lemma_pow2_pos(t);
        lemma2_to64();
        if t < 6 { lemma_pow2_strictly_increases(t, 6); }
        let v = ry + rz + x.c;
        lemma_fundamental_div_mod(dv - v, p);
        lemma_fundamental_div_mod(v, p);
        lemma_mod_bound(v, p);
        let k = (dv - v) / p;
        assert(dv == p * (k + v / p) + v % p) by (nonlinear_arith) requires dv - v == p * k + 0, v == p * (v / p) + v % p;
        lemma_mod_multiples_vanish(k + v / p, v % p, p);
        lemma_small_mod((v % p) as nat, p as nat);
        let c = aff_cong(cs, d, x)[0];
        assert(c.r as int == v % p);
    }
}

/// §15.4 `lemma_cong_alu`, `and $-2^t`: a value with no fixed base whose low `t` bits are 0.
pub proof fn lemma_cong_and(f: Frame, v: AbsVal, xt: u64, t: u8)
    requires pure(v), 1 <= t <= 6, (xt as int) % (pow2(t as nat) as int) == 0,
    ensures rep(f, v, xt) % pow2(t as nat) as int == 0,
{
    let m = two64();
    let r = rep(f, v, xt);
    lemma2_to64();
    let q: int = match v.kind {
        Kind::Num | Kind::Ptr(_) => {
            let z = xt - bb_of(f, v) - v.range.lo;
            lemma_fundamental_div_mod(z, m);
            -(z / m)
        },
        _ => 0,
    };
    assert(r == xt + m * q);
    let ptq = (xt as int) / pow2(t as nat) as int;
    lemma_pow2_pos(t as nat);
    lemma_fundamental_div_mod(xt as int, pow2(t as nat) as int);
    lemma_pow2_adds(t as nat, (64 - t) as nat);
    assert(r == pow2(t as nat) * (ptq + pow2((64 - t) as nat) * q)) by (nonlinear_arith)
        requires r == xt + m * q, xt == pow2(t as nat) * ptq + 0, m == pow2(t as nat) * pow2((64 - t) as nat);
    lemma_dvd(r, t as nat, t as nat, ptq + pow2((64 - t) as nat) * q);
}

pub open spec fn bb_of(f: Frame, v: AbsVal) -> int { match v.kind { Kind::Ptr(rg) => base(f, rg), _ => 0 } }

// ---- the step ----

/// A variable the step does not write keeps its value.
proof fn lemma_same(e: Env, f: Frame, i: Instr, s: MState, t: MState, v: Var)
    requires frame_alu(i, s, t), !kill_alu(i)(v),
    ensures same_at(e, f, s, t, v),
{
    if let Var::G(r) = v {
        lemma_gpr_of(r);
    }
}

/// A variable kept has one value before and after.
proof fn lemma_kept_val(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, v: Var)
    requires desc(e, f, a, s), frame_alu(i, s, t), keep_v(a, b, kill_alu(i), v), b2.gpr == b.gpr, b2.stk == b.stk,
    ensures nu(e, f, b2, t)(v) == nu(e, f, a, s)(v),
{
    lemma_val_eq(e, f, a, a, b, s, v);
    lemma_same(e, f, i, s, t, v);
    if let Var::S(o) = v {
        assert(read64(t, addr(f, Region::Stack, o as int)) == read64(s, addr(f, Region::Stack, o as int)));
    }
}

/// The values the generators read: `d`'s and the registers', with their `AbsVal`s.
pub open spec fn ctx_ok(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr) -> bool {
    &&& wd(i) == Some(d) && frame_alu(i, s, t) && val_alu(i, s, t) && rel_ok(e, f, a, s) && desc(e, f, a, s)
    &&& b2.gpr == b.gpr && b2.stk == b.stk && a.gpr.len() == 16 && b.gpr.len() == 16
    &&& forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k])
    &&& forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] b.gpr[k], t.gpr[k])
    &&& forall|v: Var| keep_v(a, b, kill_alu(i), v) ==> #[trigger] nu(e, f, b2, t)(v) == nu(e, f, a, s)(v)
}

/// The exact affine value of `d`.
#[verifier::spinoff_prover]
proof fn lemma_aff_val(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr, x: Aff)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d), aff(i) == Some(x), ex(a, b, d, x),
    ensures nu(e, f, b2, t)(Var::G(d)) == x.sy * nu(e, f, a, s)(Var::G(x.y)) + x.sz * nu(e, f, a, s)(Var::G(x.z)) + x.c,
{
    hide(desc);
    lemma_gpr_of(d);
    lemma_gpr_of(x.y);
    lemma_gpr_of(x.z);
    lemma_exact(f, b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)], t.gpr[gi(d)], s.gpr[gi(x.y)], s.gpr[gi(x.z)]);
}

/// `ex` bounds the constant.
proof fn lemma_ex_c(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal)
    requires ex1(vd, x, vy) || ex2(vd, x, vy, vz),
    ensures cbound(x.c),
{
}

/// The self-update relates `d`'s old and new values as `upd` says.
#[verifier::spinoff_prover]
proof fn lemma_upd_sem(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr, u: Upd)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d), upd(i, a, b, d) == Some(u),
    ensures
        u.ms * nu(e, f, a, s)(Var::G(d)) >= u.p * nu(e, f, b2, t)(Var::G(d)) + u.ql,
        u.ms * nu(e, f, a, s)(Var::G(d)) <= u.p * nu(e, f, b2, t)(Var::G(d)) + u.qh,
{
    hide(desc);
    lemma_gpr_of(d);
    let (o, nn) = (nu(e, f, a, s)(Var::G(d)), nu(e, f, b2, t)(Var::G(d)));
    match aff(i) {
        Some(x) => {
            lemma_ex_c(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)]);
            lemma_aff_val(e, f, i, a, b, b2, s, t, d, x);
            let zv = nu(e, f, a, s)(Var::G(x.z));
            assert((x.sz as int) * zv == 0) by (nonlinear_arith) requires x.sz == 0;
            assert(nn == x.sy * o + x.c);
        },
        None => {
            let k = shr_t(i)->Some_0;
            lemma_rel_gen_shift(f, a.gpr[gi(d)], b.gpr[gi(d)], s.gpr[gi(d)], t.gpr[gi(d)], k);
            lemma2_to64();
            if k < 16 { lemma_pow2_strictly_increases(k as nat, 16); }
        },
    }
}

/// The rewritten facts hold, from `a`'s facts, the kept variables' values and the self-update's relation.
#[verifier::spinoff_prover]
proof fn lemma_rws_u(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, a: AbsSt, b: AbsSt, i: Instr, d: Gpr, u: Upd)
    requires
        forall|k: int| 0 <= k < a.rel.facts.len() ==> holds(na, #[trigger] a.rel.facts[k]),
        forall|v: Var| keep_v(a, b, kill_alu(i), v) ==> #[trigger] nb(v) == na(v),
        u.ms * na(Var::G(d)) >= u.p * nb(Var::G(d)) + u.ql, u.ms * na(Var::G(d)) <= u.p * nb(Var::G(d)) + u.qh,
    ensures forall|j: int| 0 <= j < rws_u(a, b, i, d, u).len() ==> holds(nb, #[trigger] rws_u(a, b, i, d, u)[j]),
{
    let p = |g: Fact| rw_ok(a, b, i, d, u, g);
    let m = |g: Fact| rw(g, d, u)->Some_0;
    let fl = a.rel.facts.filter(p);
    assert forall|j: int| 0 <= j < rws_u(a, b, i, d, u).len() implies holds(nb, #[trigger] rws_u(a, b, i, d, u)[j]) by {
        a.rel.facts.lemma_filter_pred(p, j);
        let k = lemma_filter_src(a.rel.facts, p, j);
        let g = a.rel.facts[k];
        assert(holds(na, g));
        if g.t0.a != 0 && !on(g.t0, d) { assert(keep_v(a, b, kill_alu(i), g.t0.v)); }
        if g.t1.a != 0 && !on(g.t1, d) { assert(keep_v(a, b, kill_alu(i), g.t1.v)); }
        if g.t2.a != 0 && !on(g.t2, d) { assert(keep_v(a, b, kill_alu(i), g.t2.v)); }
        lemma_rel_inc_rewrite(na, nb, g, d, u);
        assert(rws_u(a, b, i, d, u)[j] == m(fl[j]));
    }
}

/// The rewritten facts hold.
#[verifier::spinoff_prover]
proof fn lemma_rws(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d),
    ensures forall|j: int| 0 <= j < rws(a, b, i, d).len() ==> holds(nu(e, f, b2, t), #[trigger] rws(a, b, i, d)[j]),
{
    hide(desc);
    hide(upd);
    if let Some(u) = upd(i, a, b, d) {
        lemma_upd_sem(e, f, i, a, b, b2, s, t, d, u);
        reveal(rel_ok);
        lemma_rws_u(nu(e, f, a, s), nu(e, f, b2, t), a, b, i, d, u);
    }
}

/// The generated equality holds.
#[verifier::spinoff_prover]
proof fn lemma_geq(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d),
    ensures forall|j: int| 0 <= j < gen_eq(i, a, b, d).len() ==> holds(nu(e, f, b2, t), #[trigger] gen_eq(i, a, b, d)[j]),
{
    hide(desc);
    hide(ex1);
    hide(ex2);
    let (na, nb) = (nu(e, f, a, s), nu(e, f, b2, t));
    if let Some(x) = aff(i) {
        if src_keep(a, b, i, x) && small(x.sy) && small(x.sz) && ex(a, b, d, x) {
            lemma_aff_val(e, f, i, a, b, b2, s, t, d, x);
            let (yv, zv) = (na(Var::G(x.y)), na(Var::G(x.z)));
            if x.sy != 0 { assert(nb(Var::G(x.y)) == yv); } else { assert(x.sy * yv == 0 && x.sy * nb(Var::G(x.y)) == 0); }
            if x.sz != 0 { assert(nb(Var::G(x.z)) == zv); } else { assert(x.sz * zv == 0 && x.sz * nb(Var::G(x.z)) == 0); }
            lemma_ex_c(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)]);
            lemma_rel_gen_arith(nb, d, x, yv, zv);
        }
    }
}

/// The constant's facts and congruence hold.
#[verifier::spinoff_prover]
proof fn lemma_cst(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d),
    ensures
        forall|j: int| 0 <= j < const_facts(b, d).len() ==> holds(nu(e, f, b2, t), #[trigger] const_facts(b, d)[j]),
        forall|j: int| 0 <= j < const_cong(b, d).len() ==> cong_holds(nu(e, f, b2, t), #[trigger] const_cong(b, d)[j]),
{
    hide(desc);
    let nb = nu(e, f, b2, t);
    let v = b.gpr[gi(d)];
    if cst_v(v) {
        lemma_gpr_of(d);
        lemma_rel_gen_const(f, nb, d, v, t.gpr[gi(d)]);
        lemma2_to64();
        let dv = nb(Var::G(d));
        let g0 = Fact { t0: Term { v: Var::G(d), a: 1 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: (-v.range.lo) as i128 };
        let g1 = Fact { t0: Term { v: Var::G(d), a: -1i64 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: v.range.lo };
        assert(const_facts(b, d) == seq![g0, g1]);
        assert(lin(nb, g0) == dv) by (nonlinear_arith) requires lin(nb, g0) == 1 * dv + 0 * dv + 0 * dv;
        assert(lin(nb, g1) == -dv) by (nonlinear_arith) requires lin(nb, g1) == -1 * dv + 0 * dv + 0 * dv;
        assert(holds(nb, g0) && holds(nb, g1));
        lemma_mod_bound(v.range.lo as int, 64);
        assert(cong_holds(nb, const_cong(b, d)[0]));
    }
}

/// The generated congruences hold.
#[verifier::spinoff_prover]
proof fn lemma_gcong(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d),
    ensures forall|j: int| 0 <= j < gen_cong(i, a, b, d).len() ==> cong_holds(nu(e, f, b2, t), #[trigger] gen_cong(i, a, b, d)[j]),
{
    hide(desc);
    let (na, nb) = (nu(e, f, a, s), nu(e, f, b2, t));
    let c1 = match aff(i) {
        Some(x) => if ex(a, b, d, x) { aff_cong(a.rel.cong, d, x) } else { seq![] },
        None => seq![],
    };
    let c2 = match and_t(i) {
        Some(tt) => if pure(b.gpr[gi(d)]) { seq![Cong { v: Var::G(d), t: tt, r: 0 }] } else { seq![] },
        None => seq![],
    };
    assert(gen_cong(i, a, b, d) == c1 + c2);
    if let Some(x) = aff(i) {
        if ex(a, b, d, x) {
            lemma_aff_val(e, f, i, a, b, b2, s, t, d, x);
            reveal(rel_ok);
            let cs = a.rel.cong;
            assert forall|k: int| 0 <= k < cs.len() && cs[k].v == Var::G(x.y) implies
                na(Var::G(x.y)) % pow2(#[trigger] cs[k].t as nat) as int == cs[k].r as int by {
                assert(cong_holds(na, cs[k]));
            }
            assert forall|k: int| 0 <= k < cs.len() && cs[k].v == Var::G(x.z) implies
                na(Var::G(x.z)) % pow2(#[trigger] cs[k].t as nat) as int == cs[k].r as int by {
                assert(cong_holds(na, cs[k]));
            }
            lemma_cong_alu(cs, nb, d, x, na(Var::G(x.y)), na(Var::G(x.z)));
        }
    }
    if let Some(tt) = and_t(i) {
        if pure(b.gpr[gi(d)]) {
            lemma_gpr_of(d);
            lemma_cong_and(f, b.gpr[gi(d)], t.gpr[gi(d)], tt);
        }
    }
    assert forall|j: int| 0 <= j < gen_cong(i, a, b, d).len() implies cong_holds(nb, #[trigger] gen_cong(i, a, b, d)[j]) by {
        if j < c1.len() { assert(gen_cong(i, a, b, d)[j] == c1[j]); } else { assert(gen_cong(i, a, b, d)[j] == c2[j - c1.len()]); }
    }
}

/// `rel_ok` of the successor, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_rel_alu_d(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires ctx_ok(e, f, i, a, b, b2, s, t, d),
        b2.rel == (NumRelS {
            facts: kept(a, b, kill_alu(i)).facts + rws(a, b, i, d) + gen_eq(i, a, b, d) + const_facts(b, d),
            cong: kept(a, b, kill_alu(i)).cong + gen_cong(i, a, b, d) + const_cong(b, d),
        }),
        forall|j: int| 0 <= j < kept(a, b, kill_alu(i)).facts.len() ==> holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill_alu(i)).facts[j]),
        forall|j: int| 0 <= j < kept(a, b, kill_alu(i)).cong.len() ==> cong_holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill_alu(i)).cong[j]),
    ensures rel_ok(e, f, b2, t),
{
    hide(desc);
    lemma_rws(e, f, i, a, b, b2, s, t, d);
    lemma_geq(e, f, i, a, b, b2, s, t, d);
    lemma_cst(e, f, i, a, b, b2, s, t, d);
    lemma_gcong(e, f, i, a, b, b2, s, t, d);
    let nb = nu(e, f, b2, t);
    let k = kept(a, b, kill_alu(i));
    let (r1, g1, c1) = (rws(a, b, i, d), gen_eq(i, a, b, d), const_facts(b, d));
    let (g2, c2) = (gen_cong(i, a, b, d), const_cong(b, d));
    reveal(rel_ok);
    assert forall|q: int| 0 <= q < b2.rel.facts.len() implies holds(nb, #[trigger] b2.rel.facts[q]) by {
        let (l0, l1, l2) = (k.facts.len(), k.facts.len() + r1.len(), k.facts.len() + r1.len() + g1.len());
        if q < l0 { assert(b2.rel.facts[q] == k.facts[q]); }
        else if q < l1 { assert(b2.rel.facts[q] == r1[q - l0]); }
        else if q < l2 { assert(b2.rel.facts[q] == g1[q - l1]); }
        else { assert(b2.rel.facts[q] == c1[q - l2]); }
    }
    assert forall|q: int| 0 <= q < b2.rel.cong.len() implies cong_holds(nb, #[trigger] b2.rel.cong[q]) by {
        let (l0, l1) = (k.cong.len(), k.cong.len() + g2.len());
        if q < l0 { assert(b2.rel.cong[q] == k.cong[q]); }
        else if q < l1 { assert(b2.rel.cong[q] == g2[q - l0]); }
        else { assert(b2.rel.cong[q] == c2[q - l1]); }
    }
}

/// `lemma_rel_alu` for an instruction that writes `d`.
#[verifier::spinoff_prover]
proof fn lemma_rel_alu_w(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, d: Gpr)
    requires
        alu_cls(i), wd(i) == Some(d), desc(e, f, a, s), rel_ok(e, f, a, s), desc(e, f, b, t), frame_alu(i, s, t), val_alu(i, s, t),
        s.gpr.len() == 16, b.gpr.len() == 16, b2.gpr == b.gpr, b2.stk == b.stk, b2.rel == rel_post_alu(i, a, b),
        forall|j: int| 0 <= j < kept(a, b, kill_alu(i)).facts.len() ==> holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill_alu(i)).facts[j]),
        forall|j: int| 0 <= j < kept(a, b, kill_alu(i)).cong.len() ==> cong_holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill_alu(i)).cong[j]),
    ensures rel_ok(e, f, b2, t),
{
    assert forall|v: Var| keep_v(a, b, kill_alu(i), v) implies #[trigger] nu(e, f, b2, t)(v) == nu(e, f, a, s)(v) by {
        lemma_kept_val(e, f, i, a, b, b2, s, t, v);
    }
    lemma_rel_alu_d(e, f, i, a, b, b2, s, t, d);
}

/// `sound::rel_one` for `rel_alu::alu_cls`.
#[verifier::spinoff_prover]
pub proof fn lemma_rel_alu(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires
        alu_cls(i), insn_at(e.img, pc) == Some((i, n)), post(e, i, pc, n, a) == Some(succ),
        at_pc(e, f, pc, s), desc(e, f, a, s), rel_ok(e, f, a, s),
        step(ctx_of(e.img, e.seed, f.b), s) matches StepOut::Next(t1, _) && t1 == t, at_succ(e, f, succ, j, t),
    ensures rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
{
    hide(insn_at);
    hide(post);
    hide(step);
    let b = succ[j].1;
    let b2 = succ_at(e, i, pc, n, a, succ, j);
    assert(s.gpr.len() == 16);
    lemma_step_alu(e, f, pc, s, i, n, t);
    assert(!crate::rel_mem::mem_cls(i));
    assert(b2.rel == rel_post_alu(i, a, b));
    if b.gpr.len() != 16 {
        lemma_seed_rel(e, f, b2, t);
        return;
    }
    assert(desc(e, f, b, t));
    lemma_rel_alu_k(e, f, i, a, b, b2, s, t);
}

/// `lemma_rel_alu` once the step's frame and values are known.
#[verifier::spinoff_prover]
proof fn lemma_rel_alu_k(e: Env, f: Frame, i: Instr, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState)
    requires
        alu_cls(i), desc(e, f, a, s), rel_ok(e, f, a, s), desc(e, f, b, t), frame_alu(i, s, t), val_alu(i, s, t),
        s.gpr.len() == 16, b.gpr.len() == 16, b2.gpr == b.gpr, b2.stk == b.stk, b2.rel == rel_post_alu(i, a, b),
    ensures rel_ok(e, f, b2, t),
{
    hide(desc);
    let kl = kill_alu(i);
    assert forall|v: Var| !kl(v) implies #[trigger] same_at(e, f, s, t, v) by {
        lemma_same(e, f, i, s, t, v);
    }
    lemma_rel_kill(e, f, a, b, b2, s, t, kl);
    if let Some(d) = wd(i) {
        lemma_rel_alu_w(e, f, i, a, b, b2, s, t, d);
    } else {
        reveal(rel_ok);
        assert(b2.rel == kept(a, b, kl));
    }
}

} // verus!
