//! SETcc and CMOVcc (B3d): `core2_ok` of `Instr::Setcc` and `Instr::Cmov`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, merge, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{cond_t, post_data, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx, Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_trunc_lanes;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_unarith::{lemma_ok_at, lemma_pub_at};
#[cfg(verus_keep_ghost)]
use crate::sound_val::lemma_trunc_val;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, full_w, join_range, join_val, num, num_w, trunc, wmask};
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
use vstd::prelude::*;

verus! {

/// A condition the flags' marks do not call undefined is defined.
#[verifier::spinoff_prover]
pub proof fn lemma_cond_some(c: Cond, fa: Seq<FlagT>, fl: Flags)
    requires flags_ok6(fa, fl), cond_t(fa, c) !is Undef,
    ensures cond(c, fl) is Some,
{
}

/// A public condition is the same in both runs.
#[verifier::spinoff_prover]
pub proof fn lemma_cond_pub(c: Cond, fa: Seq<FlagT>, f1: Flags, f2: Flags)
    requires flags_ok6(fa, f1), flags_ok6(fa, f2), flags_pub6(fa, f1, f2), cond_t(fa, c) is Pub,
    ensures cond(c, f1) == cond(c, f2),
{
}

/// A join describes what either side does.
pub proof fn lemma_join_val_ok(f: Frame, a: AbsVal, b: AbsVal, x: u64)
    requires val_ok(f, a, x) || val_ok(f, b, x),
    ensures val_ok(f, join_val(a, b), x),
{
    if a.kind == b.kind {
        let j = join_range(a.range, b.range);
        match a.kind {
            Kind::Ptr(r) => {
                if val_ok(f, a, x) {
                    let o = choose|o: int| ptr_off(f, r, o, x) && a.range.lo <= o <= a.range.hi && lt_ok(f, a.range.lt, o);
                    assert(ptr_off(f, r, o, x) && j.lo <= o <= j.hi && lt_ok(f, j.lt, o));
                } else {
                    let o = choose|o: int| ptr_off(f, r, o, x) && b.range.lo <= o <= b.range.hi && lt_ok(f, b.range.lt, o);
                    assert(ptr_off(f, r, o, x) && j.lo <= o <= j.hi && lt_ok(f, j.lt, o));
                }
            },
            Kind::Num => reveal(num_win),
            _ => {},
        }
    }
}

/// Facts about a flag-reading write's operands: its reads and the flags' marks.
pub open spec fn cc_flags(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState) -> bool {
    flags_ok6(a0.flags, s1.flags) && flags_ok6(a0.flags, s2.flags) && flags_pub6(a0.flags, s1.flags, s2.flags)
}

pub proof fn lemma_cc_flags(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState)
    requires desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2),
    ensures cc_flags(e, f, a0, s1, s2),
{
    lemma_desc_fl(e, f, a0, s1);
    lemma_desc_fl(e, f, a0, s2);
    lemma_agree_fl(e, f, a0, s1, s2);
}

pub open spec fn bv(b: bool) -> u64 { if b { 1u64 } else { 0u64 } }

/// The abstract value SETcc writes.
pub open spec fn sc_v(t: FlagT) -> AbsVal { num(if t is Sec { 1u8 } else { 0u8 }, num_w(Width::W1, 0, 1, None)) }

/// The step of SETcc, given its condition.
#[verifier::spinoff_prover]
pub proof fn lemma_setcc_exec(c: Ctx, s: MState, cc: Cond, dst: Opnd, b: bool)
    requires cond(cc, s.flags) == Some(b),
    ensures exec_instr(c, Instr::Setcc { c: cc, dst }, s) == write_opnd(s, dst, Width::W1, bv(b), s.rip),
{
}

/// Two runs of SETcc: the writes and what they describe.
#[verifier::spinoff_prover]
pub proof fn lemma_setcc2_rw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, cc: Cond, dst: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Setcc { c: cc, dst }, nx, a0) is Some,
    ensures
        cond(cc, s1.flags) is Some, cond(cc, s2.flags) is Some,
        ({
            let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
            let a1 = post_data(e, Instr::Setcc { c: cc, dst }, nx, a0)->Some_0;
            &&& write_opnd(s1, dst, Width::W1, bv(b1), s1.rip) is Some && write_opnd(s2, dst, Width::W1, bv(b2), s2.rip) is Some
            &&& write_opnd(s1, dst, Width::W1, bv(b1), s1.rip)->Some_0.1 == write_opnd(s2, dst, Width::W1, bv(b2), s2.rip)->Some_0.1
            &&& desc(e, f, a1, write_opnd(s1, dst, Width::W1, bv(b1), s1.rip)->Some_0.0)
            &&& desc(e, f, a1, write_opnd(s2, dst, Width::W1, bv(b2), s2.rip)->Some_0.0)
            &&& agree(e, f, a1, write_opnd(s1, dst, Width::W1, bv(b1), s1.rip)->Some_0.0,
                write_opnd(s2, dst, Width::W1, bv(b2), s2.rip)->Some_0.0)
        }),
{
    lemma_cc_flags(e, f, a0, s1, s2);
    let t = cond_t(a0.flags, cc);
    lemma_cond_some(cc, a0.flags, s1.flags);
    lemma_cond_some(cc, a0.flags, s2.flags);
    let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
    let v = sc_v(t);
    assert(wmask(Width::W1) == 1u8);
    if t is Pub {
        lemma_cond_pub(cc, a0.flags, s1.flags, s2.flags);
        lemma_lanes_refl(0u8, bv(b1));
    } else {
        assert(1u8 & 1u8 == 1u8) by (bit_vector);
        lemma_lanes_res(1u8, Width::W1, bv(b1), bv(b2));
    }
    assert(aflags(a0, a0.flags) == a0);
    lemma_wf2_post(e, f, a0, a0.flags, s1, s2, dst, Width::W1, v, bv(b1), bv(b2), nx, s1.flags, s2.flags,
        post_data(e, Instr::Setcc { c: cc, dst }, nx, a0));
    lemma_write_flags_keep(s1, dst, Width::W1, bv(b1), s1.rip);
    lemma_write_flags_keep(s2, dst, Width::W1, bv(b2), s2.rip);
}

/// Two runs of SETcc.
#[verifier::spinoff_prover]
pub proof fn lemma_setcc2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, cc: Cond, dst: Opnd)
    ensures core2_ok(e, f, c, Instr::Setcc { c: cc, dst }, a0, s1, s2, nx),
{
    let i = Instr::Setcc { c: cc, dst };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_setcc2_rw(e, f, a0, s1, s2, nx, cc, dst);
        let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
        lemma_setcc_exec(c, s1, cc, dst, b1);
        lemma_setcc_exec(c, s2, cc, dst, b2);
        lemma_write_rip(s1, dst, Width::W1, bv(b1), s1.rip);
        lemma_write_rip(s2, dst, Width::W1, bv(b2), s2.rip);
        let (t1, wl1) = write_opnd(s1, dst, Width::W1, bv(b1), s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, dst, Width::W1, bv(b2), s2.rip)->Some_0;
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, t1, t2, wl1, wl2);
    }
}

/// More secret lanes only weaken the claim.
pub proof fn lemma_lanes_or(m: u8, n: u8, x1: u64, x2: u64)
    requires lanes_eq(m, x1, x2),
    ensures lanes_eq(m | n, x1, x2), lanes_eq(n | m, x1, x2),
{
    assert forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 8 && !bit8(m | n, j) implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        crate::sound_bytes::lemma_bit8_or(m, n, j);
    }
    assert forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 8 && !bit8(n | m, j) implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        crate::sound_bytes::lemma_bit8_or(n, m, j);
    }
}

pub open spec fn cm_old(s: MState, w: Width, dst: Gpr) -> u64 { (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64 }

/// The value CMOVcc writes: `src` if the condition holds, else the destination's old value.
pub open spec fn cm_val(b: bool, v: u64, old: u64) -> u64 { if b { v } else { old } }

/// The abstract value CMOVcc writes.
pub open spec fn cm_abs(a: AbsSt, w: Width, dst: Gpr, q: AbsVal, t: FlagT) -> AbsVal {
    let jv = join_val(trunc(w, gpr(a, dst)), q);
    AbsVal { sec: jv.sec | (if t is Sec { wmask(w) } else { 0u8 }), ..jv }
}

/// The step of CMOVcc, given its condition and read.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov_exec(c: Ctx, s: MState, cc: Cond, w: Width, dst: Gpr, src: Opnd, b: bool, v: u64, rl: Seq<crate::sem::Leak>)
    requires cond(cc, s.flags) == Some(b), read_opnd(s, src, w, s.rip) == Some((v, rl)),
    ensures exec_instr(c, Instr::Cmov { c: cc, w, dst, src }, s)
        == (match write_opnd(s, Opnd::Reg(dst), w, cm_val(b, v, cm_old(s, w, dst)), s.rip) {
            Some((t, wl)) => Some((t, rl + wl)),
            None => None,
        }),
{
}

/// Two runs of CMOVcc: the value facts.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, cc: Cond, w: Width, dst: Gpr, src: Opnd,
    b1: bool, b2: bool, v1: u64, v2: u64)
    requires opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), w != Width::W16,
        cond_t(a0.flags, cc) !is Undef, cond(cc, s1.flags) == Some(b1), cond(cc, s2.flags) == Some(b2),
        rd(e, a0, src, w, nx) is Some, cond_t(a0.flags, cc) is Pub ==> b1 == b2,
        (v1 as nat) < wmod(w), (v2 as nat) < wmod(w), val_ok(f, rd(e, a0, src, w, nx)->Some_0, v1),
        val_ok(f, rd(e, a0, src, w, nx)->Some_0, v2), lanes_eq(rd(e, a0, src, w, nx)->Some_0.sec, v1, v2),
    ensures ({
        let t = cond_t(a0.flags, cc);
        let q = rd(e, a0, src, w, nx)->Some_0;
        let vv = cm_abs(a0, w, dst, q, t);
        let (r1, r2) = (cm_val(b1, v1, cm_old(s1, w, dst)), cm_val(b2, v2, cm_old(s2, w, dst)));
        &&& val_ok(f, vv, r1) && val_ok(f, vv, r2) && (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w) && lanes_eq(vv.sec, r1, r2)
    }),
{
    crate::sound_bytes::lemma_wmod_pow(w);
    let t = cond_t(a0.flags, cc);
    let q = rd(e, a0, src, w, nx)->Some_0;
    let g = gpr(a0, dst);
    let k = gpr_index(dst) as int;
    lemma_desc_fl(e, f, a0, s1);
    assert(g == a0.gpr[k]);
    assert(val_ok(f, a0.gpr[k], s1.gpr[k]) && val_ok(f, a0.gpr[k], s2.gpr[k]));
    lemma_agree_gpr(e, f, a0, s1, s2, k);
    let (o1, o2) = (cm_old(s1, w, dst), cm_old(s2, w, dst));
    vstd::arithmetic::div_mod::lemma_mod_bound(s1.gpr[k] as int, wmod(w) as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(s2.gpr[k] as int, wmod(w) as int);
    lemma_trunc_val(f, g, s1.gpr[k], w);
    lemma_trunc_val(f, g, s2.gpr[k], w);
    lemma_trunc_lanes(g.sec, s1.gpr[k], s2.gpr[k], w);
    let vv = cm_abs(a0, w, dst, q, t);
    let (r1, r2) = (cm_val(b1, v1, o1), cm_val(b2, v2, o2));
    let tr = trunc(w, g);
    lemma_join_val_ok(f, tr, q, r1);
    lemma_join_val_ok(f, tr, q, r2);
    assert(tr.sec == (if w == Width::W8 { g.sec } else { g.sec & wmask(w) }));
    let jv = join_val(tr, q);
    assert(jv.sec == tr.sec | q.sec);
    if t is Sec {
        let wm = wmask(w);
        assert(vv.sec == jv.sec | wm);
        let js = jv.sec;
        assert((js | wm) & wm == wm) by (bit_vector);
        lemma_lanes_res(vv.sec, w, r1, r2);
    } else {
        let js = jv.sec;
        assert((js | 0u8) == js) by (bit_vector);
        assert(vv.sec == jv.sec | 0u8);
        assert(b1 == b2);
        if w == Width::W8 {
            let gs = g.sec;
            assert(gs & 0xffu8 == gs) by (bit_vector);
        }
        lemma_lanes_or(tr.sec, q.sec, o1, o2);
        lemma_lanes_or(q.sec, tr.sec, v1, v2);
    }
}

/// Two runs of CMOVcc: the writes and what they describe.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov2_rw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, cc: Cond, w: Width, dst: Gpr, src: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Cmov { c: cc, w, dst, src }, nx, a0) is Some,
    ensures
        cond(cc, s1.flags) is Some, cond(cc, s2.flags) is Some,
        read_opnd(s1, src, w, s1.rip) is Some, read_opnd(s2, src, w, s2.rip) is Some,
        read_opnd(s1, src, w, s1.rip)->Some_0.1 == read_opnd(s2, src, w, s2.rip)->Some_0.1,
        ({
            let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
            let (v1, v2) = (read_opnd(s1, src, w, s1.rip)->Some_0.0, read_opnd(s2, src, w, s2.rip)->Some_0.0);
            let (r1, r2) = (cm_val(b1, v1, cm_old(s1, w, dst)), cm_val(b2, v2, cm_old(s2, w, dst)));
            let a1 = post_data(e, Instr::Cmov { c: cc, w, dst, src }, nx, a0)->Some_0;
            let o = Opnd::Reg(dst);
            &&& write_opnd(s1, o, w, r1, s1.rip) is Some && write_opnd(s2, o, w, r2, s2.rip) is Some
            &&& write_opnd(s1, o, w, r1, s1.rip)->Some_0.1 == write_opnd(s2, o, w, r2, s2.rip)->Some_0.1
            &&& desc(e, f, a1, write_opnd(s1, o, w, r1, s1.rip)->Some_0.0)
            &&& desc(e, f, a1, write_opnd(s2, o, w, r2, s2.rip)->Some_0.0)
            &&& agree(e, f, a1, write_opnd(s1, o, w, r1, s1.rip)->Some_0.0, write_opnd(s2, o, w, r2, s2.rip)->Some_0.0)
        }),
{
    lemma_cc_flags(e, f, a0, s1, s2);
    let t = cond_t(a0.flags, cc);
    assert(w != Width::W16);
    lemma_cond_some(cc, a0.flags, s1.flags);
    lemma_cond_some(cc, a0.flags, s2.flags);
    let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
    if t is Pub {
        lemma_cond_pub(cc, a0.flags, s1.flags, s2.flags);
    }
    lemma_rd1_saf(e, f, a0, s1, src, w, nx);
    lemma_rd1_saf(e, f, a0, s2, src, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, src, w, nx);
    let q = rd(e, a0, src, w, nx)->Some_0;
    let (v1, v2) = (read_opnd(s1, src, w, s1.rip)->Some_0.0, read_opnd(s2, src, w, s2.rip)->Some_0.0);
    lemma_cmov2_val(e, f, a0, s1, s2, nx, cc, w, dst, src, b1, b2, v1, v2);
    let (r1, r2) = (cm_val(b1, v1, cm_old(s1, w, dst)), cm_val(b2, v2, cm_old(s2, w, dst)));
    let vv = cm_abs(a0, w, dst, q, t);
    assert(aflags(a0, a0.flags) == a0);
    lemma_wf2_post(e, f, a0, a0.flags, s1, s2, Opnd::Reg(dst), w, vv, r1, r2, nx, s1.flags, s2.flags,
        post_data(e, Instr::Cmov { c: cc, w, dst, src }, nx, a0));
    lemma_write_flags_keep(s1, Opnd::Reg(dst), w, r1, s1.rip);
    lemma_write_flags_keep(s2, Opnd::Reg(dst), w, r2, s2.rip);
}

/// Two runs of CMOVcc.
#[verifier::spinoff_prover]
pub proof fn lemma_cmov2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, cc: Cond, w: Width, dst: Gpr,
    src: Opnd)
    ensures core2_ok(e, f, c, Instr::Cmov { c: cc, w, dst, src }, a0, s1, s2, nx),
{
    let i = Instr::Cmov { c: cc, w, dst, src };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_cmov2_rw(e, f, a0, s1, s2, nx, cc, w, dst, src);
        let (b1, b2) = (cond(cc, s1.flags)->Some_0, cond(cc, s2.flags)->Some_0);
        let (v1, rl1) = read_opnd(s1, src, w, s1.rip)->Some_0;
        let (v2, rl2) = read_opnd(s2, src, w, s2.rip)->Some_0;
        lemma_cmov_exec(c, s1, cc, w, dst, src, b1, v1, rl1);
        lemma_cmov_exec(c, s2, cc, w, dst, src, b2, v2, rl2);
        let (r1, r2) = (cm_val(b1, v1, cm_old(s1, w, dst)), cm_val(b2, v2, cm_old(s2, w, dst)));
        lemma_write_rip(s1, Opnd::Reg(dst), w, r1, s1.rip);
        lemma_write_rip(s2, Opnd::Reg(dst), w, r2, s2.rip);
        let (t1, wl1) = write_opnd(s1, Opnd::Reg(dst), w, r1, s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, Opnd::Reg(dst), w, r2, s2.rip)->Some_0;
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, t1, t2, rl1 + wl1, rl2 + wl2);
    }
}

} // verus!
