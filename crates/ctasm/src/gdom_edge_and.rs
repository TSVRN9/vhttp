//! CT-ASM GDOM AND-EFF (NUMC, COORD-CT104; docs/design/ct-asm.md §16.3 `p_rem`): `and y, d` (64-bit registers) with
//! one operand a constant `m` (`gdom_prem::andk`) writes `d' = x & m` for the other operand `x`, so `d' <= x` and,
//! when `m`'s low `t` bits are 0, `d' ≡ 0 (mod 2^t)` (SDM AND). `lemma_edge_and` is L9's obligation for that part.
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
use crate::rel::rep;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{alu_cls, gi};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::{uv, uvl};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::s1_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_rel_alu::{lemma_exec_alu, lemma_uv_rep};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, lemma_pow2_unfold, pow2};

verus! {

/// `tzc(m, k)` low bits of `m` are 0.
proof fn lemma_tzc(m: u64, k: nat)
    ensures tzc(m, k) <= k, m as int % pow2(tzc(m, k)) as int == 0,
    decreases k,
{
    if k == 0 || m == 0 || m % 2 == 1 {
        lemma2_to64();
    } else {
        let h = m / 2;
        let t = tzc(h, (k - 1) as nat);
        lemma_tzc(h, (k - 1) as nat);
        lemma_pow2_unfold(t + 1);
        lemma_pow2_pos(t);
        let p = pow2(t) as int;
        lemma_fundamental_div_mod(h as int, p);
        let q = h as int / p;
        assert(m as int == (2 * p) * q) by (nonlinear_arith) requires m as int == 2 * h as int, h as int == p * q + 0;
        lemma_mod_multiples_basic(q, 2 * p);
        assert(q * (2 * p) == (2 * p) * q) by (nonlinear_arith);
    }
}

/// `x & m` is at most `x`, and a multiple of `2^t` when `m` is.
proof fn lemma_and_bits(x: u64, m: u64, t: nat)
    requires t < 64, m as int % pow2(t) as int == 0,
    ensures (x & m) <= x, (x & m) as int % pow2(t) as int == 0,
{
    assert((x & m) <= x) by (bit_vector);
    lemma_pow2_pos(t);
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(t, 64);
    lemma2_to64();
    let p = pow2(t) as u64;
    assert(p as int == pow2(t));
    let k = (pow2(t) - 1) as u64;
    assert(vstd::bits::low_bits_mask(t) as u64 == k);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(m, t);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(x & m, t);
    assert(m % p == 0u64);
    assert(m & k == 0u64);
    assert(m & k == 0u64 ==> (x & m) & k == 0u64) by (bit_vector);
    assert((x & m) % p == 0u64);
}

/// `x & m` clears only `x`'s low `t` bits when `m` with them set covers `x` (`mcov`).
proof fn lemma_and_cov(x: u64, m: u64, t: nat)
    requires t < 64, m as int % pow2(t) as int == 0, x as int <= (m | ((pow2(t) - 1) as u64)) as int,
        ((m | ((pow2(t) - 1) as u64)) >> 1u64) & !(m | ((pow2(t) - 1) as u64)) == 0u64,
    ensures x as int - (x & m) as int <= pow2(t) - 1,
{
    lemma_pow2_pos(t);
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(t, 64);
    lemma2_to64();
    let low = (pow2(t) - 1) as u64;
    assert(vstd::bits::low_bits_mask(t) as u64 == low);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(m, t);
    assert(m & low == 0u64);
    let mm = m | low;
    assert(((x & m) as u128) + ((x & low) as u128) == (x as u128)) by (bit_vector)
        requires m & low == 0u64, (mm >> 1u64) & !mm == 0u64, x <= mm, mm == m | low;
    assert(x & low <= low) by (bit_vector);
}

/// What `and y, d` (64-bit registers) writes.
#[verifier::spinoff_prover]
proof fn lemma_and_val(i: Instr, u: MState, t: MState, d: Gpr, y: Gpr)
    requires i == (Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(y) }), u.gpr.len() == 16,
        crate::sem_alu::alu_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr[gi(d)] == u.gpr[gi(d)] & u.gpr[gi(y)],
{
    hide(crate::sem_alu::alu_flags);
    lemma_gpr_of(d);
    lemma_gpr_of(y);
    lemma2_to64();
    let (a1, b1) = (u.gpr[gi(d)], u.gpr[gi(y)]);
    lemma_small_mod(a1 as nat, 0x1_0000_0000_0000_0000nat);
    lemma_small_mod(b1 as nat, 0x1_0000_0000_0000_0000nat);
    lemma_small_mod((a1 & b1) as nat, 0x1_0000_0000_0000_0000nat);
}

/// What a step of `and y, d` (64-bit registers) writes.
#[verifier::spinoff_prover]
proof fn lemma_and_step(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, d: Gpr, y: Gpr)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), s.gpr.len() == 16,
        i == (Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(y) }),
        crate::sem::step(crate::theorem::ctx_of(e.img, e.seed, f.b), s) matches crate::sem::StepOut::Next(t1, _) && t1 == t,
    ensures t.gpr[gi(d)] == s.gpr[gi(d)] & s.gpr[gi(y)],
{
    hide(crate::sem::step);
    hide(at_pc);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::sem_alu::alu_exec);
    assert(alu_cls(i));
    lemma_exec_alu(e, f, pc, s, i, n, t);
    lemma_and_val(i, s1_alu_mov(s, n), t, d, y);
}

/// What `and $k, d` (64-bit, `k < 0`) writes.
#[verifier::spinoff_prover]
proof fn lemma_and_val_imm(i: Instr, u: MState, t: MState, d: Gpr, k: i64)
    requires i == (Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) }), k < 0, u.gpr.len() == 16,
        crate::sem_alu::alu_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr[gi(d)] == u.gpr[gi(d)] & neg64(k),
{
    hide(crate::sem_alu::alu_flags);
    lemma_gpr_of(d);
    lemma2_to64();
    let a1 = u.gpr[gi(d)];
    lemma_small_mod(a1 as nat, 0x1_0000_0000_0000_0000nat);
    lemma_small_mod(neg64(k) as nat, 0x1_0000_0000_0000_0000nat);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(k as int, 0x1_0000_0000_0000_0000int);
    lemma_small_mod((a1 & neg64(k)) as nat, 0x1_0000_0000_0000_0000nat);
}

/// What a step of `and $k, d` (64-bit, `k < 0`) writes.
#[verifier::spinoff_prover]
proof fn lemma_and_step_imm(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, d: Gpr, k: i64)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), s.gpr.len() == 16, k < 0,
        i == (Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) }),
        crate::sem::step(crate::theorem::ctx_of(e.img, e.seed, f.b), s) matches crate::sem::StepOut::Next(t1, _) && t1 == t,
    ensures t.gpr[gi(d)] == s.gpr[gi(d)] & neg64(k),
{
    hide(crate::sem::step);
    hide(at_pc);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::sem_alu::alu_exec);
    hide(neg64);
    assert(alu_cls(i));
    lemma_exec_alu(e, f, pc, s, i, n, t);
    lemma_and_val_imm(i, s1_alu_mov(s, n), t, d, k);
}

/// What 32-bit `and $k, d` writes.
#[verifier::spinoff_prover]
proof fn lemma_and_val32(i: Instr, u: MState, t: MState, d: Gpr, k: i64)
    requires i == (Instr::Alu { op: Alu::And, w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Imm(k) }), u.gpr.len() == 16,
        crate::sem_alu::alu_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr[gi(d)] == u.gpr[gi(d)] & low32(k),
{
    hide(crate::sem_alu::alu_flags);
    lemma_gpr_of(d);
    let (a1, m) = (u.gpr[gi(d)], low32(k));
    let al = (a1 as nat % 0x1_0000_0000nat) as u64;
    assert(al == a1 % 0x1_0000_0000u64);
    assert(al & m == a1 & m && a1 & m <= m) by (bit_vector) requires al == a1 % 0x1_0000_0000u64, m < 0x1_0000_0000u64;
    lemma_small_mod((a1 & m) as nat, 0x1_0000_0000nat);
}

/// What 32-bit `mov y, d` writes.
#[verifier::spinoff_prover]
proof fn lemma_mov_val32(i: Instr, u: MState, t: MState, d: Gpr, y: Gpr)
    requires i == (Instr::Mov { w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Reg(y) }), u.gpr.len() == 16,
        crate::sem_mov::mov_exec(i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr[gi(d)] == u.gpr[gi(y)] & 0xffff_ffff,
{
    lemma_gpr_of(d);
    lemma_gpr_of(y);
    let a1 = u.gpr[gi(y)];
    let al = (a1 as nat % 0x1_0000_0000nat) as u64;
    assert(al == a1 % 0x1_0000_0000u64);
    assert(al == a1 & 0xffff_ffff) by (bit_vector) requires al == a1 % 0x1_0000_0000u64;
    lemma_small_mod(al as nat, 0x1_0000_0000nat);
}

/// What a step of 32-bit `and $k, d` or `mov y, d` writes (AND-32).
#[verifier::spinoff_prover]
proof fn lemma_and_step32(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, t: MState, d: Gpr, x: Gpr, m: u64)
    requires at_pc(e, f, pc, s), crate::judge::insn_at(e.img, pc) == Some((i, n)), s.gpr.len() == 16, andk(i, a) == Some((d, x, m)),
        i matches Instr::Alu { w, .. } ==> w == Width::W4,
        crate::sem::step(crate::theorem::ctx_of(e.img, e.seed, f.b), s) matches crate::sem::StepOut::Next(t1, _) && t1 == t,
    ensures t.gpr[gi(d)] == s.gpr[gi(x)] & m,
{
    hide(crate::sem::step);
    hide(at_pc);
    hide(crate::sem::exec_ctl);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(crate::sem_alu::alu_exec);
    hide(crate::sem_mov::mov_exec);
    hide(low32);
    hide(andm);
    assert(alu_cls(i));
    lemma_exec_alu(e, f, pc, s, i, n, t);
    match i {
        Instr::Alu { src: Opnd::Imm(k), .. } => lemma_and_val32(i, s1_alu_mov(s, n), t, d, k),
        _ => lemma_mov_val32(i, s1_alu_mov(s, n), t, d, x),
    }
}

/// The values an AND-EFF step reads and writes: `Post(d)` is `Pre(x) & m`, both registers' own values.
#[verifier::spinoff_prover]
proof fn lemma_and_regs(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int,
    d: Gpr, x: Gpr, m: u64)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j), andk(i, a) == Some((d, x, m)), uvl(a.gpr[gi(x)]), uv(succ[j].1.gpr[gi(d)]),
    ensures ({
        let nn = nu2(e, f, a, s, succ[j].1, t);
        &&& nn(EV::Post(Var::G(d))) == (s.gpr[gi(x)] & m) as int
        &&& nn(EV::Pre(Var::G(x))) == s.gpr[gi(x)] as int
        &&& uv(a.gpr[gi(x)]) ==> s.gpr[gi(x)] as int <= a.gpr[gi(x)].range.hi
    }),
{
    hide(desc);
    hide(rep);
    let b = succ[j].1;
    crate::gdom_eff::lemma_ctx_parts(e, f, pc, a, s, i, n, succ, t, j);
    if i is Mov || i->Alu_w == Width::W4 {
        lemma_and_step32(e, f, pc, a, s, i, n, t, d, x, m);
        lemma_gpr_of(d);
        lemma_gpr_of(x);
        assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
        crate::sound_rel_ref::lemma_val_g(e, f, a, s, x);
        lemma_uv_rep(f, b.gpr[gi(d)], t.gpr[gi(d)]);
        return;
    }
    if let Instr::Alu { src: Opnd::Imm(k), .. } = i {
        lemma_and_step_imm(e, f, pc, s, i, n, t, d, k);
        lemma_gpr_of(d);
        assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
        crate::sound_rel_ref::lemma_val_g(e, f, a, s, x);
        lemma_uv_rep(f, b.gpr[gi(d)], t.gpr[gi(d)]);
        return;
    }
    let y = i->Alu_src->Reg_0;
    lemma_and_step(e, f, pc, s, i, n, t, d, y);
    lemma_gpr_of(d);
    lemma_gpr_of(x);
    lemma_gpr_of(y);
    let (vd, vy) = (s.gpr[gi(d)], s.gpr[gi(y)]);
    // the constant operand reads as `m`
    let c = if x == d { y } else { d };
    assert(val_ok(f, a.gpr[gi(c)], s.gpr[gi(c)]));
    assert(s.gpr[gi(c)] == m);
    assert(val_ok(f, a.gpr[gi(x)], s.gpr[gi(x)]));
    crate::sound_rel_ref::lemma_val_g(e, f, a, s, x);
    lemma_uv_rep(f, b.gpr[gi(d)], t.gpr[gi(d)]);
    assert(t.gpr[gi(d)] == s.gpr[gi(x)] & m) by {
        if x == d { assert(vd & vy == vd & m); } else { assert(vd & vy == m & vy); assert(m & vy == vy & m) by (bit_vector); }
    }
}

/// AND-EFF's facts from the values (`lemma_and_regs`), over any valuation.
proof fn lemma_and_lin(nn: spec_fn(EV) -> int, pd: EV, px: EV, xv: u64, m: u64, hi: int)
    requires nn(pd) == (xv & m) as int, nn(px) == xv as int,
    ensures ({
        let t = tzc(m, 63);
        &&& gholds(nn, LF { ts: d2(pd, px), c: 0 })
        &&& t >= 1 ==> gcong(nn, LC { ts: seq![(pd, 1int)], t, r: 0 })
        &&& mcov(m, t, hi) && xv as int <= hi ==> gholds(nn, LF { ts: d2(px, pd), c: -(pow2(t) - 1) })
    }),
{
    let t = tzc(m, 63);
    lemma_tzc(m, 63);
    lemma_and_bits(xv, m, t);
    lemma_glin2(nn, pd, px);
    lemma_glin2(nn, px, pd);
    lemma_glin1(nn, pd);
    if mcov(m, t, hi) && xv as int <= hi { lemma_and_cov(xv, m, t); }
}

proof fn lemma_glin2(nn: spec_fn(EV) -> int, p: EV, q: EV)
    ensures glin(nn, d2(p, q)) == nn(p) - nn(q),
{
    let s = d2(p, q);
    assert(s.drop_last() =~= seq![(p, 1int)]);
    assert(s.drop_last().drop_last() =~= Seq::<(EV, int)>::empty());
    reveal_with_fuel(glin, 3);
}

proof fn lemma_glin1(nn: spec_fn(EV) -> int, p: EV)
    ensures glin(nn, seq![(p, 1int)]) == nn(p),
{
    assert(seq![(p, 1int)].drop_last() =~= Seq::<(EV, int)>::empty());
    reveal_with_fuel(glin, 2);
}

/// AND-EFF's facts hold over a step: `Post(d) <= Pre(x)`, `Post(d) ≡ 0 (mod 2^tzc(m, 63))` and, under `mcov`,
/// `Pre(x) - Post(d) <= 2^t - 1`.
#[verifier::spinoff_prover]
pub proof fn lemma_edge_and(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, i, n, succ, t, j),
    ensures ({
        let nn = nu2(e, f, a, s, succ[j].1, t);
        let r = rem_and(i, a, succ[j].1);
        &&& forall|q: int| 0 <= q < r.0.len() ==> gholds(nn, #[trigger] r.0[q])
        &&& forall|q: int| 0 <= q < r.1.len() ==> gcong(nn, #[trigger] r.1[q])
    }),
{
    hide(gctx);
    let b = succ[j].1;
    let nn = nu2(e, f, a, s, b, t);
    let r = rem_and(i, a, b);
    if let Some((d, x, m)) = andk(i, a) {
        if uvl(a.gpr[gi(x)]) && uv(b.gpr[gi(d)]) {
            lemma_and_regs(e, f, pc, a, s, i, n, succ, t, j, d, x, m);
            let hi = a.gpr[gi(x)].range.hi as int;
            let (pd, px) = (EV::Post(Var::G(d)), EV::Pre(Var::G(x)));
            lemma_and_lin(nn, pd, px, s.gpr[gi(x)], m, hi);
            let tt = tzc(m, 63);
            let f0 = seq![LF { ts: d2(pd, px), c: 0 }];
            let f1 = if uv(a.gpr[gi(x)]) && mcov(m, tt, hi) { seq![LF { ts: d2(px, pd), c: -(pow2(tt) - 1) }] } else { seq![] };
            assert(r.0 == f0 + f1);
            assert forall|q: int| 0 <= q < r.0.len() implies gholds(nn, #[trigger] r.0[q]) by {
                if q >= 1 { assert(r.0[q] == f1[q - 1]); }
            }
        }
    }
}

} // verus!
