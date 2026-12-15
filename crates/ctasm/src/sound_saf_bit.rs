//! BT, BTS, BTR, BTC (B3d): `core2_ok` of `Instr::Bit`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{fl6, ft, post_bit, post_data, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem_flag::{bit_loc, bit_new, bt_flags};
#[cfg(verus_keep_ghost)]
use crate::sem_shift::with_flags as sflags;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::lemma_mask_lanes_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_trunc_lanes, lemma_wmod_pow};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_bitm::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, full_w, num, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

pub open spec fn bt_ok(w: Width, dst: Opnd, bo: Opnd) -> bool {
    w != Width::W1 && w != Width::W16 && (bo is Imm || bo is Reg) && (dst is Reg || dst is Mem) && !(dst is Mem && bo is Reg)
}

/// The bit a run selects.
pub open spec fn bi_k(s: MState, w: Width, bo: Opnd) -> nat {
    match bo {
        Opnd::Imm(k) => ((k as int % 256) % wbits(w) as int) as nat,
        Opnd::Reg(r) => (sx(w, s.gpr[gpr_index(r) as int] as nat) % wbits(w) as int) as nat,
        _ => 0,
    }
}

pub open spec fn bi_r(op: BitOp, w: Width, s: MState, bo: Opnd, v: u64) -> u64 { bn(op, v, 1u64 << (bi_k(s, w, bo) as u64)) }

pub open spec fn bi_c(w: Width, s: MState, bo: Opnd, v: u64) -> bool { bit(v as nat, bi_k(s, w, bo)) }

pub open spec fn bi_bsec(a: AbsSt, w: Width, bo: Opnd) -> bool {
    match bo { Opnd::Reg(r) => gpr(a, r).sec & wmask(w) != 0u8, _ => false }
}

pub open spec fn bi_cf(a: AbsSt, w: Width, bo: Opnd, p: AbsVal) -> bool {
    match bo {
        Opnd::Imm(k) => bit8(p.sec, ((k as int % 256) % wbits(w) as int) / 8),
        _ => bi_bsec(a, w, bo) || p.sec & wmask(w) != 0u8,
    }
}

pub open spec fn bi_sec(a: AbsSt, w: Width, bo: Opnd, p: AbsVal) -> u8 {
    (p.sec | (if bi_bsec(a, w, bo) { 0xffu8 } else { 0u8 })) & wmask(w)
}

pub open spec fn bi_nf(a: AbsSt, cf: bool) -> Seq<FlagT> {
    fl6(ft(cf), FlagT::Undef, FlagT::Undef, a.flags[3], FlagT::Undef, FlagT::Undef)
}

/// `post_bit` as the flags and the write.
pub proof fn lemma_post_bit_eq(e: Env, a: AbsSt, op: BitOp, w: Width, dst: Opnd, bo: Opnd, nx: u64)
    requires post_bit(e, a, op, w, dst, bo, nx) is Some,
    ensures bt_ok(w, dst, bo), rd(e, a, dst, w, nx) is Some, ({
        let p = rd(e, a, dst, w, nx)->Some_0;
        let nf = bi_nf(a, bi_cf(a, w, bo, p));
        let v = num(bi_sec(a, w, bo, p), full_w(w));
        &&& op is Bt ==> post_bit(e, a, op, w, dst, bo, nx) == Some(aflags(a, nf))
        &&& !(op is Bt) ==> post_bit(e, a, op, w, dst, bo, nx) == wr(e, aflags(a, nf), dst, w, v, nx)
    }),
{
    reveal(post_bit);
}

/// A load is below the modulus of its width.
pub proof fn lemma_le_lt_saf(m: Map<u64, u8>, a: u64, n: nat)
    ensures le_bytes(m, a, n) < pow256(n),
    decreases n,
{
    if n > 0 {
        lemma_le_lt_saf(m, wrap(a + 1), (n - 1) as nat);
        let l = le_bytes(m, wrap(a + 1), (n - 1) as nat);
        let pp = pow256((n - 1) as nat);
        assert(pow256(n) == 256 * pp);
        assert(le_bytes(m, a, n) == m[a] as nat + 0x100 * l);
        assert(le_bytes(m, a, n) < pow256(n)) by (nonlinear_arith)
            requires le_bytes(m, a, n) == m[a] as nat + 0x100 * l, (m[a] as nat) < 256, l < pp, pow256(n) == 256 * pp;
    }
}

/// The selected bit is inside the width.
pub proof fn lemma_bi_k_lt(s: MState, w: Width, bo: Opnd)
    requires w != Width::W1 && w != Width::W16,
    ensures bi_k(s, w, bo) < wbits(w), wbits(w) <= 64, wbits(w) > 0,
{
    assert(wbits(w) > 0);
    match bo {
        Opnd::Imm(i) => { lemma_mod_bound((i as int % 256), wbits(w) as int); },
        Opnd::Reg(r) => { lemma_mod_bound(sx(w, s.gpr[gpr_index(r) as int] as nat), wbits(w) as int); },
        _ => {},
    }
}

/// The step of a bit test on a register, given its read.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_exec_reg(c: Ctx, s: MState, op: BitOp, w: Width, d: Gpr, bo: Opnd, v: u64, rl: Seq<crate::sem::Leak>)
    requires bt_ok(w, Opnd::Reg(d), bo), read_opnd(s, Opnd::Reg(d), w, s.rip) == Some((v, rl)),
    ensures ({
        let (k, r, cf) = (bi_k(s, w, bo), bi_r(op, w, s, bo, v), bi_c(w, s, bo, v));
        exec_instr(c, Instr::Bit { op, w, dst: Opnd::Reg(d), bit: bo }, s) == (if op is Bt {
            Some((sflags(s, bt_flags(s.flags, cf)), rl))
        } else {
            match write_opnd(s, Opnd::Reg(d), w, r, s.rip) {
                Some((s2, wl)) => Some((sflags(s2, bt_flags(s.flags, cf)), rl + wl)),
                None => None,
            }
        })
    }),
{
    lemma_wmod_pow(w);
    lemma_bi_k_lt(s, w, bo);
    lemma_bit_bv(op, v, bi_k(s, w, bo));
}

/// The memory facts of a bit test on memory.
pub proof fn lemma_bit_mem_facts(s: MState, w: Width, m: Mem, bo: Opnd, v: u64, rl: Seq<crate::sem::Leak>)
    requires bt_ok(w, Opnd::Mem(m), bo), read_opnd(s, Opnd::Mem(m), w, s.rip) == Some((v, rl)),
    ensures ({
        let a = ea(s, m, s.rip);
        let nb = width_bytes(w);
        &&& bit_loc(s, w, bo, true) == Some((0int, bi_k(s, w, bo))) && wrap(a as int + 0 * nb as int) == a
        &&& read_mem(s, a, nb) == Some(v as nat) && rl == seq![Leak::Rd(a, nb)] && bi_k(s, w, bo) < wbits(w)
    }),
{
    lemma_wmod_pow(w);
    lemma_bi_k_lt(s, w, bo);
    let a = ea(s, m, s.rip);
    let nb = width_bytes(w);
    lemma_le_lt_saf(s.mem, a, nb);
    crate::sound_lane::lemma_wrap_id(a as int);
    assert(bo is Imm);
    assert(read_mem(s, a, nb) is Some);
    let x = read_mem(s, a, nb)->Some_0;
    assert(v == x as u64 && x < pow256(nb) && pow256(nb) == wmod(w));
    assert(wmod(w) <= 0x1_0000_0000_0000_0000);
}

/// A bit test on memory without a write.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_exec_mem_bt(c: Ctx, s: MState, w: Width, m: Mem, bo: Opnd, v: u64, rl: Seq<crate::sem::Leak>)
    requires bt_ok(w, Opnd::Mem(m), bo), read_opnd(s, Opnd::Mem(m), w, s.rip) == Some((v, rl)),
    ensures exec_instr(c, Instr::Bit { op: BitOp::Bt, w, dst: Opnd::Mem(m), bit: bo }, s)
        == Some((sflags(s, bt_flags(s.flags, bi_c(w, s, bo, v))), rl)),
{
    lemma_bit_mem_facts(s, w, m, bo, v, rl);
}

pub proof fn lemma_leak_cat(a: u64, nb: nat)
    ensures seq![Leak::Rd(a, nb), Leak::Wr(a, nb)] == seq![Leak::Rd(a, nb)] + seq![Leak::Wr(a, nb)],
{
    assert(seq![Leak::Rd(a, nb), Leak::Wr(a, nb)] =~= seq![Leak::Rd(a, nb)] + seq![Leak::Wr(a, nb)]);
}

/// A bit test on memory with a write.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_exec_mem_w(c: Ctx, s: MState, op: BitOp, w: Width, m: Mem, bo: Opnd, v: u64, rl: Seq<crate::sem::Leak>)
    requires bt_ok(w, Opnd::Mem(m), bo), read_opnd(s, Opnd::Mem(m), w, s.rip) == Some((v, rl)), !(op is Bt),
    ensures exec_instr(c, Instr::Bit { op, w, dst: Opnd::Mem(m), bit: bo }, s)
        == (match write_opnd(s, Opnd::Mem(m), w, bi_r(op, w, s, bo, v), s.rip) {
            Some((s2, wl)) => Some((sflags(s2, bt_flags(s.flags, bi_c(w, s, bo, v))), rl + wl)),
            None => None,
        }),
{
    lemma_bit_mem_facts(s, w, m, bo, v, rl);
    lemma_bit_bv(op, v, bi_k(s, w, bo));
    let a = ea(s, m, s.rip);
    let nb = width_bytes(w);
    let k = bi_k(s, w, bo);
    let r = bi_r(op, w, s, bo, v);
    assert(bit_new(op, v as nat, k) == r as nat);
    assert(write_opnd(s, Opnd::Mem(m), w, r, s.rip) == (match write_mem(s, a, nb, r as nat) {
        Some(s2) => Some((s2, seq![Leak::Wr(a, nb)])),
        None => None,
    }));
    lemma_leak_cat(a, nb);
}

/// Two runs of a bit test with a public index: the new value's lanes, and the tested bit.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_pure_imm(op: BitOp, w: Width, ps: u8, v1: u64, v2: u64, idx: nat)
    requires w == Width::W2 || w == Width::W4 || w == Width::W8, idx < wbits(w), (v1 as nat) < wmod(w), (v2 as nat) < wmod(w),
        lanes_eq(ps, v1, v2),
    ensures
        (bn(op, v1, 1u64 << (idx as u64)) as nat) < wmod(w), (bn(op, v2, 1u64 << (idx as u64)) as nat) < wmod(w),
        lanes_eq(ps & wmask(w), bn(op, v1, 1u64 << (idx as u64)), bn(op, v2, 1u64 << (idx as u64))),
        !bit8(ps, (idx / 8) as int) ==> bit(v1 as nat, idx) == bit(v2 as nat, idx),
{
    lemma_wmod_pow(w);
    let m = 1u64 << (idx as u64);
    lemma_bn_lt(op, w, v1, idx);
    lemma_bn_lt(op, w, v2, idx);
    lemma_bn_lanes(op, ps, v1, v2, m);
    lemma_mask_lanes_alu_mov(ps, w, bn(op, v1, m), bn(op, v2, m));
    lemma_bit_bv(BitOp::Bt, v1, idx);
    lemma_bit_bv(BitOp::Bt, v2, idx);
    lemma_bit_byte(v1, idx);
    lemma_bit_byte(v2, idx);
    if !bit8(ps, (idx / 8) as int) {
        assert(byte_of(v1 as int, (idx / 8) as int) == byte_of(v2 as int, (idx / 8) as int));
    }
}

/// Two runs of a bit test with a register index.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_pure_reg(op: BitOp, w: Width, ps: u8, gs: u8, v1: u64, v2: u64, d1: u64, d2: u64)
    requires w == Width::W2 || w == Width::W4 || w == Width::W8, (v1 as nat) < wmod(w), (v2 as nat) < wmod(w),
        lanes_eq(ps, v1, v2), lanes_eq(gs, d1, d2),
    ensures ({
        let (i1, i2) = ((sx(w, d1 as nat) % wbits(w) as int) as nat, (sx(w, d2 as nat) % wbits(w) as int) as nat);
        let bs = gs & wmask(w) != 0u8;
        &&& i1 < wbits(w) && i2 < wbits(w)
        &&& (bn(op, v1, 1u64 << (i1 as u64)) as nat) < wmod(w) && (bn(op, v2, 1u64 << (i2 as u64)) as nat) < wmod(w)
        &&& lanes_eq((ps | (if bs { 0xffu8 } else { 0u8 })) & wmask(w), bn(op, v1, 1u64 << (i1 as u64)), bn(op, v2, 1u64 << (i2 as u64)))
        &&& !(bs || ps & wmask(w) != 0u8) ==> bit(v1 as nat, i1) == bit(v2 as nat, i2)
    }),
{
    lemma_wmod_pow(w);
    let (i1, i2) = ((sx(w, d1 as nat) % wbits(w) as int) as nat, (sx(w, d2 as nat) % wbits(w) as int) as nat);
    assert(wbits(w) > 0 && wbits(w) <= 64);
    lemma_mod_bound(sx(w, d1 as nat), wbits(w) as int);
    lemma_mod_bound(sx(w, d2 as nat), wbits(w) as int);
    let bs = gs & wmask(w) != 0u8;
    let wm = wmask(w);
    let (m1, m2) = (1u64 << (i1 as u64), 1u64 << (i2 as u64));
    lemma_bn_lt(op, w, v1, i1);
    lemma_bn_lt(op, w, v2, i2);
    if bs {
        let o = ps | 0xffu8;
        let wl: u8 = wm; let pp: u8 = ps;
        assert(((pp | 0xffu8) & wl) == wl) by (bit_vector);
        assert((o & wm) == wm);
        assert(wm & wm == wm) by { let q: u8 = wm; assert(q & q == q) by (bit_vector); }
        lemma_lanes_res(wm, w, bn(op, v1, m1), bn(op, v2, m2));
    } else {
        lemma_trunc_lanes(gs, d1, d2, w);
        assert((gs & wm) & wm == 0u8) by { assert(gs & wm == 0u8 ==> (gs & wm) & wm == 0u8) by (bit_vector); }
        lemma_mod_bound(d1 as int, wmod(w) as int);
        lemma_mod_bound(d2 as int, wmod(w) as int);
        lemma_pub_eq(gs & wm, w, (d1 as nat % wmod(w)) as u64, (d2 as nat % wmod(w)) as u64);
        assert(sx(w, d1 as nat) == sx(w, d2 as nat));
        assert(i1 == i2);
        lemma_bit_pure_imm(op, w, ps, v1, v2, i1);
        assert((ps | 0u8) == ps) by (bit_vector);
        if ps & wm == 0u8 {
            lemma_pub_eq(ps, w, v1, v2);
        }
    }
}

/// The flags of a bit test against what they are told to be.
pub proof fn lemma_bit_flags(a0: AbsSt, f1: Flags, f2: Flags, cfa: bool, c1: bool, c2: bool)
    requires flags_ok6(a0.flags, f1), flags_ok6(a0.flags, f2), flags_pub6(a0.flags, f1, f2), !cfa ==> c1 == c2,
    ensures flags_ok6(bi_nf(a0, cfa), bt_flags(f1, c1)), flags_ok6(bi_nf(a0, cfa), bt_flags(f2, c2)),
        flags_pub6(bi_nf(a0, cfa), bt_flags(f1, c1), bt_flags(f2, c2)),
{
}

/// The two runs' bit values and the tested bit.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_pure(a0: AbsSt, s1: MState, s2: MState, e: Env, f: Frame, op: BitOp, w: Width, bo: Opnd, p: AbsVal, v1: u64, v2: u64)
    requires bt_ok(w, Opnd::Reg(Gpr::Rax), bo), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2),
        (v1 as nat) < wmod(w), (v2 as nat) < wmod(w), lanes_eq(p.sec, v1, v2),
    ensures ({
        let cfa = bi_cf(a0, w, bo, p);
        let (r1, r2) = (bi_r(op, w, s1, bo, v1), bi_r(op, w, s2, bo, v2));
        &&& (!cfa ==> bi_c(w, s1, bo, v1) == bi_c(w, s2, bo, v2))
        &&& (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w) && lanes_eq(bi_sec(a0, w, bo, p), r1, r2)
    }),
{
    lemma_wmod_pow(w);
    lemma_bi_k_lt(s1, w, bo);
    lemma_bi_k_lt(s2, w, bo);
    match bo {
        Opnd::Imm(k) => {
            lemma_bit_pure_imm(op, w, p.sec, v1, v2, bi_k(s1, w, bo));
            assert((p.sec | 0u8) == p.sec) by (bit_vector);
        },
        Opnd::Reg(r) => {
            let g = gpr_index(r) as int;
            lemma_desc_fl(e, f, a0, s1);
            lemma_agree_gpr(e, f, a0, s1, s2, g);
            lemma_bit_pure_reg(op, w, p.sec, gpr(a0, r).sec, v1, v2, s1.gpr[g], s2.gpr[g]);
        },
        _ => {},
    }
}

/// Two runs of a bit test: reads, writes and what they describe.
#[verifier::spinoff_prover]
pub proof fn lemma_bit2_rw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Bit { op, w, dst, bit: bo }, nx, a0) is Some,
    ensures
        bt_ok(w, dst, bo), read_opnd(s1, dst, w, s1.rip) is Some, read_opnd(s2, dst, w, s2.rip) is Some,
        read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1,
        ({
            let a1 = post_data(e, Instr::Bit { op, w, dst, bit: bo }, nx, a0)->Some_0;
            let (v1, v2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
            let (fl1, fl2) = (bt_flags(s1.flags, bi_c(w, s1, bo, v1)), bt_flags(s2.flags, bi_c(w, s2, bo, v2)));
            let (r1, r2) = (bi_r(op, w, s1, bo, v1), bi_r(op, w, s2, bo, v2));
            &&& op is Bt ==> desc(e, f, a1, sflags(s1, fl1)) && desc(e, f, a1, sflags(s2, fl2))
                && agree(e, f, a1, sflags(s1, fl1), sflags(s2, fl2))
            &&& !(op is Bt) ==> write_opnd(s1, dst, w, r1, s1.rip) is Some && write_opnd(s2, dst, w, r2, s2.rip) is Some
                && write_opnd(s1, dst, w, r1, s1.rip)->Some_0.1 == write_opnd(s2, dst, w, r2, s2.rip)->Some_0.1
                && desc(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1))
                && desc(e, f, a1, sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
                && agree(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1),
                    sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
        }),
{
    let i = Instr::Bit { op, w, dst, bit: bo };
    assert(post_data(e, i, nx, a0) == post_bit(e, a0, op, w, dst, bo, nx));
    lemma_post_bit_eq(e, a0, op, w, dst, bo, nx);
    lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s2, dst, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, dst, w, nx);
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let (v1, v2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    lemma_bit_pure(a0, s1, s2, e, f, op, w, bo, p, v1, v2);
    let cfa = bi_cf(a0, w, bo, p);
    let nf = bi_nf(a0, cfa);
    let (c1, c2) = (bi_c(w, s1, bo, v1), bi_c(w, s2, bo, v2));
    lemma_desc_fl(e, f, a0, s1);
    lemma_desc_fl(e, f, a0, s2);
    lemma_agree_fl(e, f, a0, s1, s2);
    lemma_bit_flags(a0, s1.flags, s2.flags, cfa, c1, c2);
    let (fl1, fl2) = (bt_flags(s1.flags, c1), bt_flags(s2.flags, c2));
    if op is Bt {
        lemma_desc_flags(e, f, a0, nf, s1, fl1);
        lemma_desc_flags(e, f, a0, nf, s2, fl2);
        lemma_agree_flags(e, f, a0, nf, s1, s2, fl1, fl2);
    } else {
        let (r1, r2) = (bi_r(op, w, s1, bo, v1), bi_r(op, w, s2, bo, v2));
        let vv = num(bi_sec(a0, w, bo, p), full_w(w));
        lemma_wf2_post(e, f, a0, nf, s1, s2, dst, w, vv, r1, r2, nx, fl1, fl2, post_data(e, i, nx, a0));
    }
}

/// Two runs of BT, BTS, BTR, BTC.
#[verifier::spinoff_prover]
pub proof fn lemma_bit2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: BitOp, w: Width, dst: Opnd,
    bo: Opnd)
    ensures core2_ok(e, f, c, Instr::Bit { op, w, dst, bit: bo }, a0, s1, s2, nx),
{
    let i = Instr::Bit { op, w, dst, bit: bo };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_bit2_rw(e, f, a0, s1, s2, nx, op, w, dst, bo);
        let (v1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let (v2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
        let (fl1, fl2) = (bt_flags(s1.flags, bi_c(w, s1, bo, v1)), bt_flags(s2.flags, bi_c(w, s2, bo, v2)));
        let (r1, r2) = (bi_r(op, w, s1, bo, v1), bi_r(op, w, s2, bo, v2));
        match dst {
            Opnd::Reg(d) => {
                lemma_bit_exec_reg(c, s1, op, w, d, bo, v1, rl1);
                lemma_bit_exec_reg(c, s2, op, w, d, bo, v2, rl2);
            },
            Opnd::Mem(m) => {
                if op is Bt {
                    lemma_bit_exec_mem_bt(c, s1, w, m, bo, v1, rl1);
                    lemma_bit_exec_mem_bt(c, s2, w, m, bo, v2, rl2);
                } else {
                    lemma_bit_exec_mem_w(c, s1, op, w, m, bo, v1, rl1);
                    lemma_bit_exec_mem_w(c, s2, op, w, m, bo, v2, rl2);
                }
            },
            _ => {},
        }
        if op is Bt {
            lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, sflags(s1, fl1), sflags(s2, fl2), rl1, rl2);
        } else {
            lemma_write_rip(s1, dst, w, r1, s1.rip);
            lemma_write_rip(s2, dst, w, r2, s2.rip);
            let (u1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
            let (u2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
            lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, sflags(u1, fl1), sflags(u2, fl2), rl1 + wl1, rl2 + wl2);
        }
    }
}

} // verus!
