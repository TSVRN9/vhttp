//! The shared steps of the shift, arithmetic and flag-reader group (B3d, `sound_sh_ar_fl`): reads and writes with the
//! flags replaced after the write, lane masks of narrow results, and the next `rip`.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, set_gpr, store, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{post_data, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::sem::{exec_instr, Ctx};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::read64;
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem::{Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{read_opnd, wmod, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::sem_shift::with_flags as sflags;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_bit8_wmask, lemma_byte_trunc, lemma_low_eq, lemma_wmod_pow};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_bit8_ends;
#[cfg(verus_keep_ghost)]
use crate::sound_rd::lemma_rd1;
#[cfg(verus_keep_ghost)]
use crate::sound_val::lemma_ff;
#[cfg(verus_keep_ghost)]
use crate::sound_wr::lemma_store_keeps;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{all_pub, bit8, pub_at, wf, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::prelude::*;

verus! {

/// The flags `nf` describe the defined ones of `fl`.
pub open spec fn flags_ok6(nf: Seq<FlagT>, fl: Flags) -> bool {
    nf.len() == 6 && flag_ok(nf[0], fl.cf) && flag_ok(nf[1], fl.pf) && flag_ok(nf[2], fl.af) && flag_ok(nf[3], fl.zf)
        && flag_ok(nf[4], fl.sf) && flag_ok(nf[5], fl.of)
}

/// The flags `nf` marks public agree between `f1` and `f2`.
pub open spec fn flags_pub6(nf: Seq<FlagT>, f1: Flags, f2: Flags) -> bool {
    &&& nf.len() == 6
    &&& nf[0] is Pub ==> f1.cf == f2.cf
    &&& nf[1] is Pub ==> f1.pf == f2.pf
    &&& nf[2] is Pub ==> f1.af == f2.af
    &&& nf[3] is Pub ==> f1.zf == f2.zf
    &&& nf[4] is Pub ==> f1.sf == f2.sf
    &&& nf[5] is Pub ==> f1.of == f2.of
}

/// One run: no fault, the same `rip`, the new abstract state describes the new state.
pub open spec fn core1_ok(e: Env, f: Frame, c: Ctx, i: Instr, a0: AbsSt, s1: MState, nx: u64) -> bool {
    (opnd_ok(e) && grp(i) == Grp::ShArFl && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && a0.cmp is None && s1.rip == wrap(f.b + nx)
        && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx)) ==> {
        &&& exec_instr(c, i, s1) is Some
        &&& exec_instr(c, i, s1)->Some_0.0.rip == s1.rip
        &&& desc(e, f, post_data(e, i, nx, a0)->Some_0, exec_instr(c, i, s1)->Some_0.0)
    }
}

/// Two runs: no fault, equal events, both described and related.
pub open spec fn core2_ok(e: Env, f: Frame, c: Ctx, i: Instr, a0: AbsSt, s1: MState, s2: MState, nx: u64) -> bool {
    (opnd_ok(e) && grp(i) == Grp::ShArFl && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2)
        && a0.cmp is None && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some
        && vt_ok(e, a0, i, nx)) ==> {
        &&& exec_instr(c, i, s1) is Some && exec_instr(c, i, s2) is Some
        &&& exec_instr(c, i, s1)->Some_0.1 == exec_instr(c, i, s2)->Some_0.1
        &&& !crate::doit::doit(i) ==> crate::sem::data_operands(i, s1) == crate::sem::data_operands(i, s2)
        &&& exec_instr(c, i, s1)->Some_0.0.rip == s1.rip && exec_instr(c, i, s2)->Some_0.0.rip == s2.rip
        &&& ({
            let a1 = post_data(e, i, nx, a0)->Some_0;
            let (t1, t2) = (exec_instr(c, i, s1)->Some_0.0, exec_instr(c, i, s2)->Some_0.0);
            desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
        })
    }
}

// ---- what a description and a relation say, one fact at a time ----

#[verifier::spinoff_prover]
pub proof fn lemma_agree_gpr(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, k: int)
    requires agree(e, f, a, s1, s2), 0 <= k < 16,
    ensures lanes_eq((a.gpr[k]).sec, s1.gpr[k], s2.gpr[k]),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_agree_fl(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2), a.flags.len() == 6,
    ensures flags_pub6(a.flags, s1.flags, s2.flags),
{
    assert(a.flags[0] is Pub ==> flag_at(s1.flags, 0) == flag_at(s2.flags, 0));
    assert(a.flags[1] is Pub ==> flag_at(s1.flags, 1) == flag_at(s2.flags, 1));
    assert(a.flags[2] is Pub ==> flag_at(s1.flags, 2) == flag_at(s2.flags, 2));
    assert(a.flags[3] is Pub ==> flag_at(s1.flags, 3) == flag_at(s2.flags, 3));
    assert(a.flags[4] is Pub ==> flag_at(s1.flags, 4) == flag_at(s2.flags, 4));
    assert(a.flags[5] is Pub ==> flag_at(s1.flags, 5) == flag_at(s2.flags, 5));
}

#[verifier::spinoff_prover]
pub proof fn lemma_desc_fl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures flags_ok6(a.flags, s.flags), a.gpr.len() == 16, s.gpr.len() == 16,
{
    assert(flag_ok(a.flags[0], flag_at(s.flags, 0)) && flag_ok(a.flags[1], flag_at(s.flags, 1))
        && flag_ok(a.flags[2], flag_at(s.flags, 2)) && flag_ok(a.flags[3], flag_at(s.flags, 3))
        && flag_ok(a.flags[4], flag_at(s.flags, 4)) && flag_ok(a.flags[5], flag_at(s.flags, 5)));
}

// ---- lanes ----

/// Lanes a value below the width's modulus has beyond the width are equal (zero): a result whose low lanes are all
/// secret has equal public lanes.
pub proof fn lemma_lanes_res(sec: u8, w: Width, r1: u64, r2: u64)
    requires w != Width::W16, r1 < wmod(w), r2 < wmod(w), sec & wmask(w) == wmask(w),
    ensures lanes_eq(sec, r1, r2),
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    lemma_ff(wmask(w));
    assert forall|j: int| #![trigger byte_of(r1 as int, j)] 0 <= j < 8 && !bit8(sec, j) implies byte_of(r1 as int, j) == byte_of(r2 as int, j) by {
        lemma_bit8_wmask(sec, w, j);
        lemma_bit8_wmask(0xffu8, w, j);
        lemma_bit8_ends(j);
        let m = wmask(w);
        assert(0xffu8 & m == m) by (bit_vector);
        lemma_byte_trunc(r1 as int, n, j);
        lemma_byte_trunc(r2 as int, n, j);
        lemma_small_mod(r1 as nat, pow256(n) as nat);
        lemma_small_mod(r2 as nat, pow256(n) as nat);
    }
}

/// A value whose low lanes are all public in both runs is the same value.
pub proof fn lemma_pub_eq(sec: u8, w: Width, x1: u64, x2: u64)
    requires w != Width::W16, lanes_eq(sec, x1, x2), sec & wmask(w) == 0, x1 < wmod(w), x2 < wmod(w),
    ensures x1 == x2,
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    assert forall|i: int| 0 <= i < n implies byte_of(x1 as int, i) == byte_of(x2 as int, i) by {
        lemma_bit8_wmask(sec, w, i);
        lemma_bit8_ends(i);
        assert(!bit8(sec & wmask(w), i));
    }
    lemma_low_eq(x1 as int, x2 as int, n);
    lemma_small_mod(x1 as nat, pow256(n) as nat);
    lemma_small_mod(x2 as nat, pow256(n) as nat);
}

// ---- reads ----

/// A value `rd` describes is below the width's modulus.
pub proof fn lemma_rd_lt(e: Env, f: Frame, a: AbsSt, o: Opnd, w: Width, nx: u64, x: u64)
    requires rd(e, a, o, w, nx) is Some, val_ok(f, rd(e, a, o, w, nx)->Some_0, x),
    ensures x < wmod(w),
{
    if w != Width::W8 && w != Width::W16 {
        match o {
            Opnd::Mem(m) => { assert(rd(e, a, o, w, nx)->Some_0.kind is Num); },
            _ => {},
        }
    }
}

/// One run's read: `rd1` as the facts a step reads.
pub proof fn lemma_rd1_saf(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64)
    requires (o is Mem ==> rel_ok(e, f, a, s)), opnd_ok(e), rd(e, a, o, w, nx) is Some, desc(e, f, a, s), s.rip == wrap(f.b + nx),
    ensures
        read_opnd(s, o, w, s.rip) is Some,
        val_ok(f, rd(e, a, o, w, nx)->Some_0, read_opnd(s, o, w, s.rip)->Some_0.0),
        read_opnd(s, o, w, s.rip)->Some_0.0 < wmod(w),
{
    assert(rd1(e, f, a, s, o, w, nx));
    lemma_rd_lt(e, f, a, o, w, nx, read_opnd(s, o, w, s.rip)->Some_0.0);
}

/// Two runs' reads: `rd2` as the facts a step reads.
pub proof fn lemma_rd2_saf(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64)
    requires (o is Mem ==> rel_ok(e, f, a, s1)), (o is Mem ==> rel_ok(e, f, a, s2)), opnd_ok(e), rd(e, a, o, w, nx) is Some, desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2),
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
    ensures
        read_opnd(s1, o, w, s1.rip) is Some, read_opnd(s2, o, w, s2.rip) is Some,
        read_opnd(s1, o, w, s1.rip)->Some_0.1 == read_opnd(s2, o, w, s2.rip)->Some_0.1,
        lanes_eq(rd(e, a, o, w, nx)->Some_0.sec, read_opnd(s1, o, w, s1.rip)->Some_0.0, read_opnd(s2, o, w, s2.rip)->Some_0.0),
{
    assert(rd2(e, f, a, s1, s2, o, w, nx));
}

// ---- writes with the flags replaced ----

/// `wr` commutes with replacing the flags, and keeps the recorded comparison.
pub proof fn lemma_wr_aflags(e: Env, a: AbsSt, nf: Seq<FlagT>, o: Opnd, w: Width, v: AbsVal, nx: u64)
    ensures
        wr(e, aflags(a, nf), o, w, v, nx) == match wr(e, a, o, w, v, nx) { Some(b) => Some(aflags(b, nf)), None => None },
        wr(e, a, o, w, v, nx) is Some ==> wr(e, a, o, w, v, nx)->Some_0.cmp == a.cmp,
{
    if w != Width::W16 {
        match o {
            Opnd::Mem(m) => {
                reveal(crate::judge_mem::acc);
                reveal(crate::judge_mem::span_rel);
                let n = width_bytes(w);
                if crate::judge_mem::acc(e, a, m, nx, n, true) is Some {
                    let (r, rg) = crate::judge_mem::acc(e, a, m, nx, n, true)->Some_0;
                    let sec = |j: int| bit8(v.sec, j);
                    lemma_store_keeps(a, r, rg, n, sec, v, w == Width::W8);
                    reveal(store);
                    assert(store(aflags(a, nf), r, rg, n, sec, v, w == Width::W8) == aflags(store(a, r, rg, n, sec, v, w == Width::W8), nf));
                }
            },
            _ => {},
        }
    }
}

/// The flags changed after a step: the state a write left is described by the result with the new flags.
pub proof fn lemma_desc_flags(e: Env, f: Frame, a2: AbsSt, nf: Seq<FlagT>, t: MState, fl: Flags)
    requires desc(e, f, a2, t), a2.cmp is None, flags_ok6(nf, fl),
    ensures desc(e, f, aflags(a2, nf), sflags(t, fl)),
{
    let a3 = aflags(a2, nf);
    let t3 = sflags(t, fl);
    assert(frame_ok(e, f, t3));
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] a3.flags[k], flag_at(t3.flags, k)) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
    }
    assert forall|j: int| 0 <= j < a3.stk.len() implies slot_ok(e, f, #[trigger] a3.stk[j], t3) by {
        assert(slot_ok(e, f, a2.stk[j], t));
    }
}

/// Two runs, the flags changed.
pub proof fn lemma_agree_flags(e: Env, f: Frame, a2: AbsSt, nf: Seq<FlagT>, t1: MState, t2: MState, f1: Flags, f2: Flags)
    requires agree(e, f, a2, t1, t2), flags_pub6(nf, f1, f2), nf.len() == 6,
    ensures agree(e, f, aflags(a2, nf), sflags(t1, f1), sflags(t2, f2)),
{
    let a3 = aflags(a2, nf);
    let (u1, u2) = (sflags(t1, f1), sflags(t2, f2));
    assert forall|k: int| 0 <= k < 6 implies (#[trigger] a3.flags[k]) is Pub ==> flag_at(u1.flags, k) == flag_at(u2.flags, k) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
    }
    assert forall|j: int| 0 <= j < a3.stk.len() implies slot_eq(e, f, #[trigger] a3.stk[j], u1, u2) by {
        assert(slot_eq(e, f, a2.stk[j], t1, t2));
    }
    assert forall|r: Region, o: int| #[trigger] pub_at(a3, r, o) && in_reg(e, f, r, o) implies u1.mem[addr(f, r, o)] == u2.mem[addr(f, r, o)] by {
        assert(pub_at(a2, r, o));
    }
}

/// One run's write, then the flags: no fault, and the new abstract state describes the new state.
pub proof fn lemma_wf1(e: Env, f: Frame, a: AbsSt, nf: Seq<FlagT>, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64,
    nx: u64, fl: Flags)
    requires (o is Mem ==> rel_ok(e, f, a, s)), opnd_ok(e), desc(e, f, a, s), a.cmp is None, flags_ok6(nf, fl), val_ok(f, v, x),
        wr(e, a, o, w, v, nx) is Some, s.rip == wrap(f.b + nx),
    ensures
        write_opnd(s, o, w, x, s.rip) is Some,
        desc(e, f, aflags(wr(e, a, o, w, v, nx)->Some_0, nf), sflags(write_opnd(s, o, w, x, s.rip)->Some_0.0, fl)),
{
    assert(wr1(e, f, a, s, o, w, v, x, nx));
    lemma_wr_aflags(e, a, nf, o, w, v, nx);
    lemma_desc_flags(e, f, wr(e, a, o, w, v, nx)->Some_0, nf, write_opnd(s, o, w, x, s.rip)->Some_0.0, fl);
}

/// Two runs' writes, then the flags: the same events, both described and related.
pub proof fn lemma_wf2(e: Env, f: Frame, a: AbsSt, nf: Seq<FlagT>, s1: MState, s2: MState, o: Opnd, w: Width,
    v: AbsVal, x1: u64, x2: u64, nx: u64, f1: Flags, f2: Flags)
    requires (o is Mem ==> rel_ok(e, f, a, s1)), (o is Mem ==> rel_ok(e, f, a, s2)), opnd_ok(e), desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None,
        flags_ok6(nf, f1), flags_ok6(nf, f2), flags_pub6(nf, f1, f2),
        val_ok(f, v, x1), val_ok(f, v, x2), lanes_eq(v.sec, x1, x2), wr(e, a, o, w, v, nx) is Some,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
    ensures
        write_opnd(s1, o, w, x1, s1.rip) is Some, write_opnd(s2, o, w, x2, s2.rip) is Some,
        write_opnd(s1, o, w, x1, s1.rip)->Some_0.1 == write_opnd(s2, o, w, x2, s2.rip)->Some_0.1,
        ({
            let a3 = aflags(wr(e, a, o, w, v, nx)->Some_0, nf);
            let (t1, t2) = (sflags(write_opnd(s1, o, w, x1, s1.rip)->Some_0.0, f1), sflags(write_opnd(s2, o, w, x2, s2.rip)->Some_0.0, f2));
            desc(e, f, a3, t1) && desc(e, f, a3, t2) && agree(e, f, a3, t1, t2)
        }),
{
    assert(wr1(e, f, a, s1, o, w, v, x1, nx));
    assert(wr1(e, f, a, s2, o, w, v, x2, nx));
    assert(wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx));
    lemma_wr_aflags(e, a, nf, o, w, v, nx);
    let a2 = wr(e, a, o, w, v, nx)->Some_0;
    let (t1, t2) = (write_opnd(s1, o, w, x1, s1.rip)->Some_0.0, write_opnd(s2, o, w, x2, s2.rip)->Some_0.0);
    lemma_desc_flags(e, f, a2, nf, t1, f1);
    lemma_desc_flags(e, f, a2, nf, t2, f2);
    lemma_agree_flags(e, f, a2, nf, t1, t2, f1, f2);
}

// ---- the recorded comparison and the fetch change nothing a step reads ----

/// The public intervals ignore the recorded comparison.
pub proof fn lemma_pub_at_cmp(a: AbsSt, c: Option<CmpFact>, r: Region, o: int)
    ensures pub_at(AbsSt { cmp: c, ..a }, r, o) == pub_at(a, r, o),
{
    let a2 = AbsSt { cmp: c, ..a };
    assert(a2.mem == a.mem);
    if pub_at(a, r, o) {
        let (i, j) = choose|i: int, j: int| #![trigger a.mem[i].ivs[j]] 0 <= i < a.mem.len() && a.mem[i].region == r && 0 <= j < a.mem[i].ivs.len()
            && !a.mem[i].ivs[j].2 && a.mem[i].ivs[j].0 <= o < a.mem[i].ivs[j].1;
        assert(a2.mem[i].ivs[j] == a.mem[i].ivs[j]);
    }
    if pub_at(a2, r, o) {
        let (i, j) = choose|i: int, j: int| #![trigger a2.mem[i].ivs[j]] 0 <= i < a2.mem.len() && a2.mem[i].region == r && 0 <= j < a2.mem[i].ivs.len()
            && !a2.mem[i].ivs[j].2 && a2.mem[i].ivs[j].0 <= o < a2.mem[i].ivs[j].1;
        assert(a.mem[i].ivs[j] == a2.mem[i].ivs[j]);
    }
}

/// `rd` ignores the recorded comparison.
pub proof fn lemma_rd_cmp(e: Env, a: AbsSt, c: Option<CmpFact>, o: Opnd, w: Width, nx: u64)
    ensures rd(e, AbsSt { cmp: c, ..a }, o, w, nx) == rd(e, a, o, w, nx),
{
    match o {
        Opnd::Mem(m) => lemma_rd_cmp_mem(e, a, c, m, w, nx),
        _ => {},
    }
}

/// `lemma_rd_cmp`'s memory operand (split for its rlimit).
pub proof fn lemma_rd_cmp_mem(e: Env, a: AbsSt, c: Option<CmpFact>, m: Mem, w: Width, nx: u64)
    ensures rd(e, AbsSt { cmp: c, ..a }, Opnd::Mem(m), w, nx) == rd(e, a, Opnd::Mem(m), w, nx),
{
    lemma_acc_cmp(e, a, c, m, nx, width_bytes(w));
    if let Some((r, rg)) = crate::judge_mem::acc(e, a, m, nx, width_bytes(w), false) {
        lemma_load_cmp(e, a, c, r, rg, w);
    }
}

/// `acc` (a read) ignores the recorded comparison.
#[verifier::spinoff_prover]
pub proof fn lemma_acc_cmp(e: Env, a: AbsSt, c: Option<CmpFact>, m: Mem, nx: u64, n: nat)
    ensures crate::judge_mem::acc(e, AbsSt { cmp: c, ..a }, m, nx, n, false) == crate::judge_mem::acc(e, a, m, nx, n, false),
{
    reveal(crate::judge_mem::acc);
    reveal(crate::judge_mem::span_rel);
}

/// `load` ignores the recorded comparison.
#[verifier::spinoff_prover]
pub proof fn lemma_load_cmp(e: Env, a: AbsSt, c: Option<CmpFact>, r: Region, rg: Range, w: Width)
    ensures crate::judge_mem::load(e, AbsSt { cmp: c, ..a }, r, rg, w) == crate::judge_mem::load(e, a, r, rg, w),
{
    let a2 = AbsSt { cmp: c, ..a };
    assert forall|j: int| crate::judge_mem::mem_sec(a2, r, rg, j) == crate::judge_mem::mem_sec(a, r, rg, j) by {
        assert(all_pub(a2, r, rg.lo + j, rg.hi + j) == all_pub(a, r, rg.lo + j, rg.hi + j)) by {
            assert forall|q: int| pub_at(a2, r, q) == pub_at(a, r, q) by { lemma_pub_at_cmp(a, c, r, q); }
        }
    }
}

/// `vt_ok` ignores the recorded comparison.
pub proof fn lemma_vt_cmp(e: Env, a: AbsSt, i: Instr, nx: u64)
    requires grp(i) == Grp::ShArFl,
    ensures crate::judge_post::vt_ok(e, AbsSt { cmp: None, ..a }, i, nx) == crate::judge_post::vt_ok(e, a, i, nx),
{
    if let Instr::Sh { w, dst, .. } = i {
        lemma_rd_cmp(e, a, None, dst, w, nx);
    }
}

/// The fetch moves `rip` only, and the recorded comparison is dropped: the description holds.
pub proof fn lemma_desc_adv(e: Env, f: Frame, a: AbsSt, s: MState, t: MState)
    requires desc(e, f, a, s), t.gpr == s.gpr, t.xmm == s.xmm, t.flags == s.flags, t.mem == s.mem, t.wr == s.wr,
    ensures desc(e, f, AbsSt { cmp: None, ..a }, t),
{
    assert(frame_ok(e, f, t));
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_ok(e, f, #[trigger] a.stk[j], t) by {
        assert(slot_ok(e, f, a.stk[j], s));
    }
}

pub proof fn lemma_agree_adv(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, t1: MState, t2: MState)
    requires agree(e, f, a, s1, s2), t1.gpr == s1.gpr, t1.xmm == s1.xmm, t1.flags == s1.flags, t1.mem == s1.mem,
        t2.gpr == s2.gpr, t2.xmm == s2.xmm, t2.flags == s2.flags, t2.mem == s2.mem,
    ensures agree(e, f, AbsSt { cmp: None, ..a }, t1, t2),
{
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_eq(e, f, #[trigger] a.stk[j], t1, t2) by {
        assert(slot_eq(e, f, a.stk[j], s1, s2));
    }
    let a2 = AbsSt { cmp: None, ..a };
    assert forall|r: Region, o: int| #[trigger] pub_at(a2, r, o) && in_reg(e, f, r, o) implies t1.mem[addr(f, r, o)] == t2.mem[addr(f, r, o)] by {
        lemma_pub_at_cmp(a, None, r, o);
    }
}

// ---- the next rip ----

/// The `rip` after an instruction of `n` bytes at offset `pc` is the next offset's address.
pub proof fn lemma_next_rip(f: Frame, pc: u64, n: nat, s: MState)
    requires s.rip == wrap(f.b + pc), f.b + pc + n <= crate::seed::user_top(),
    ensures ((s.rip + n) % 0x1_0000_0000_0000_0000int) as u64 == wrap(f.b + (pc + n) as u64),
{
    assert(crate::seed::user_top() < 0x1_0000_0000_0000_0000int);
    assert(((pc + n) as u64) as int == pc + n);
}

/// The two-run finisher, for any instruction: the exec results are known, so `exec_instr` is never unfolded.
#[verifier::spinoff_prover]
pub proof fn lemma_core2_fin(e: Env, f: Frame, c: Ctx, i: Instr, a0: AbsSt, s1: MState, s2: MState, nx: u64, t1: MState,
    t2: MState, l1: Seq<crate::sem::Leak>, l2: Seq<crate::sem::Leak>)
    requires
        exec_instr(c, i, s1) == Some((t1, l1)), exec_instr(c, i, s2) == Some((t2, l2)), l1 == l2,
        !crate::doit::doit(i) ==> crate::sem::data_operands(i, s1) == crate::sem::data_operands(i, s2),
        t1.rip == s1.rip, t2.rip == s2.rip,
        post_data(e, i, nx, a0) is Some ==> {
            let a1 = post_data(e, i, nx, a0)->Some_0;
            desc(e, f, a1, t1) && desc(e, f, a1, t2) && agree(e, f, a1, t1, t2)
        },
    ensures core2_ok(e, f, c, i, a0, s1, s2, nx),
{
}

/// A write keeps `rip`.
pub proof fn lemma_write_rip(s: MState, o: Opnd, w: Width, v: u64, nx: u64)
    requires write_opnd(s, o, w, v, nx) is Some,
    ensures write_opnd(s, o, w, v, nx)->Some_0.0.rip == s.rip,
{
}

/// A value agrees with itself.
pub proof fn lemma_lanes_refl(m: u8, x: u64)
    ensures lanes_eq(m, x, x),
{
}

/// Two runs' writes, then the flags, against the abstract successor `a1` as the judge computes it.
pub proof fn lemma_wf2_post(e: Env, f: Frame, a0: AbsSt, nf: Seq<FlagT>, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal,
    x1: u64, x2: u64, nx: u64, fl1: Flags, fl2: Flags, a1: Option<AbsSt>)
    requires (o is Mem ==> rel_ok(e, f, a0, s1)), (o is Mem ==> rel_ok(e, f, a0, s2)), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        flags_ok6(nf, fl1), flags_ok6(nf, fl2), flags_pub6(nf, fl1, fl2), val_ok(f, v, x1), val_ok(f, v, x2),
        lanes_eq(v.sec, x1, x2), a1 == wr(e, aflags(a0, nf), o, w, v, nx), a1 is Some,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
    ensures
        write_opnd(s1, o, w, x1, s1.rip) is Some, write_opnd(s2, o, w, x2, s2.rip) is Some,
        write_opnd(s1, o, w, x1, s1.rip)->Some_0.1 == write_opnd(s2, o, w, x2, s2.rip)->Some_0.1,
        desc(e, f, a1->Some_0, sflags(write_opnd(s1, o, w, x1, s1.rip)->Some_0.0, fl1)),
        desc(e, f, a1->Some_0, sflags(write_opnd(s2, o, w, x2, s2.rip)->Some_0.0, fl2)),
        agree(e, f, a1->Some_0, sflags(write_opnd(s1, o, w, x1, s1.rip)->Some_0.0, fl1),
            sflags(write_opnd(s2, o, w, x2, s2.rip)->Some_0.0, fl2)),
{
    lemma_wr_aflags(e, a0, nf, o, w, v, nx);
    lemma_wf2(e, f, a0, nf, s1, s2, o, w, v, x1, x2, nx, fl1, fl2);
}

/// A write keeps the flags.
pub proof fn lemma_write_flags_keep(s: MState, o: Opnd, w: Width, v: u64, nx: u64)
    requires write_opnd(s, o, w, v, nx) is Some,
    ensures write_opnd(s, o, w, v, nx)->Some_0.0.flags == s.flags,
        sflags(write_opnd(s, o, w, v, nx)->Some_0.0, s.flags) == write_opnd(s, o, w, v, nx)->Some_0.0,
{
}

/// A state agrees with itself.
#[verifier::spinoff_prover]
pub proof fn lemma_agree_refl(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures agree(e, f, a, s, s),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] a.gpr[k]).sec, s.gpr[k], s.gpr[k]) by {
        lemma_lanes_refl(a.gpr[k].sec, s.gpr[k]);
    }
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] a.xmm[k], s.xmm[k], s.xmm[k]) by {}
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_eq(e, f, #[trigger] a.stk[j], s, s) by {
        if in_reg(e, f, Region::Stack, a.stk[j].0 as int) && in_reg(e, f, Region::Stack, a.stk[j].0 + 7) {
            lemma_lanes_refl(a.stk[j].1.sec, read64(s, addr(f, Region::Stack, a.stk[j].0 as int))->Some_0);
        }
    }
}

} // verus!
