//! B3d: SHLD and SHRD (`sem_shift::exec_shift`, `judge_post::post_shd`) are sound.
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{count_imm, fl6, ft, post_data, post_shd, vt_ok};
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{data_operands, exec_instr, Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem_shift::{count_val, with_flags as sflags};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_math::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_sh::lemma_cnt_eq;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, full_w, num, wf, wmask};
use vstd::prelude::*;

verus! {

/// The flags `post_shd` records.
pub open spec fn shd_nf(w: Width, count: Count, fa: Seq<FlagT>, s: bool) -> Seq<FlagT> {
    match count_imm(count) {
        None => fl6(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef),
        Some(k) => {
            let t = shift_count(w, k);
            if t == 0 { fa } else { fl6(ft(s), ft(s), FlagT::Undef, ft(s), ft(s), if t == 1 { ft(s) } else { FlagT::Undef }) }
        },
    }
}

/// `post_shd`'s other tests.
pub open spec fn shd_defined(w: Width, count: Count) -> bool {
    match count_imm(count) { Some(k) => shift_count(w, k) <= wbits(w), None => w == Width::W4 || w == Width::W8 }
}

/// The count of a defined double shift is at most the width.
pub proof fn lemma_shd_some(left: bool, w: Width, x: u64, y: u64, cnt: nat, count: Count)
    requires w != Width::W16, shd_defined(w, count), count_imm(count) is Some ==> cnt == count_imm(count)->Some_0,
        count is Cl ==> cnt < 256,
    ensures shd_val(left, w, x, y, cnt) is Some,
{
    lemma_wmod_p2(w);
}

/// What a double shift's flags satisfy.
pub open spec fn sd_facts(w: Width, cnt: nat, fc: Flags, g: Flags) -> bool {
    let t = shift_count(w, cnt);
    &&& t == 0 ==> g == fc
    &&& t != 0 ==> g.cf is Some && g.pf is Some && g.zf is Some && g.sf is Some && g.af is None && ((g.of is Some) == (t == 1))
}

#[verifier::spinoff_prover]
pub proof fn lemma_sd_facts(left: bool, w: Width, x: u64, y: u64, cnt: nat, fc: Flags)
    requires w != Width::W16, shd_val(left, w, x, y, cnt) is Some,
    ensures sd_facts(w, cnt, fc, flags_shd(left, w, x, y, cnt, fc)),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_sd_nf_abs(w: Width, count: Count, fa: Seq<FlagT>, s: bool, cnt: nat, fc: Flags, g: Flags)
    requires w != Width::W16, flags_ok6(fa, fc), count_imm(count) is Some ==> cnt == count_imm(count)->Some_0,
        count_imm(count) is Some ==> sd_facts(w, cnt, fc, g),
    ensures flags_ok6(shd_nf(w, count, fa, s), g),
{
    if let Some(k) = count_imm(count) {
        assert(shift_count(w, cnt) == shift_count(w, k));
    }
}

/// A double shift by a nonzero count leaves flags that do not depend on the old ones.
#[verifier::spinoff_prover]
pub proof fn lemma_sd_eq(left: bool, w: Width, x: u64, y: u64, cnt: nat, f1: Flags, f2: Flags)
    requires shift_count(w, cnt) != 0,
    ensures flags_shd(left, w, x, y, cnt, f1) == flags_shd(left, w, x, y, cnt, f2),
{
}

/// The flags marked public agree.
#[verifier::spinoff_prover]
pub proof fn lemma_sd_pub_abs(w: Width, count: Count, fa: Seq<FlagT>, s: bool, cnt: nat, f1: Flags, f2: Flags, g1: Flags,
    g2: Flags)
    requires w != Width::W16, fa.len() == 6, flags_pub6(fa, f1, f2), count_imm(count) is Some ==> cnt == count_imm(count)->Some_0,
        count_imm(count) is Some ==> (shift_count(w, cnt) == 0 ==> g1 == f1 && g2 == f2),
        count_imm(count) is Some ==> (shift_count(w, cnt) != 0 ==> (!s ==> g1 == g2)),
    ensures flags_pub6(shd_nf(w, count, fa, s), g1, g2),
{
    if let Some(k) = count_imm(count) {
        assert(shift_count(w, cnt) == shift_count(w, k));
    }
}

/// The value-level facts of two runs of a double shift.
#[verifier::spinoff_prover]
pub proof fn lemma_shd_pure2(left: bool, w: Width, count: Count, p: AbsVal, q: AbsVal, rcx: u8, x1: u64, x2: u64, y1: u64, y2: u64,
    cnt1: nat, cnt2: nat, fa: Seq<FlagT>, f1: Flags, f2: Flags)
    requires w != Width::W16, x1 < wmod(w), x2 < wmod(w), y1 < wmod(w), y2 < wmod(w), lanes_eq(p.sec, x1, x2),
        lanes_eq(q.sec, y1, y2), flags_ok6(fa, f1), flags_ok6(fa, f2), flags_pub6(fa, f1, f2), shd_defined(w, count),
        count_imm(count) is Some ==> cnt1 == count_imm(count)->Some_0 && cnt2 == count_imm(count)->Some_0,
        (count is Cl && !bit8(rcx, 0)) ==> cnt1 == cnt2, count is Cl ==> cnt1 < 256 && cnt2 < 256,
    ensures ({
        let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(rcx, 0));
        let sec = if s { wmask(w) } else { 0u8 };
        let nf = shd_nf(w, count, fa, s);
        &&& shd_val(left, w, x1, y1, cnt1) is Some && shd_val(left, w, x2, y2, cnt2) is Some
        &&& lanes_eq(sec, shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0)
        &&& shd_val(left, w, x1, y1, cnt1)->Some_0 < wmod(w) && shd_val(left, w, x2, y2, cnt2)->Some_0 < wmod(w)
        &&& flags_ok6(nf, flags_shd(left, w, x1, y1, cnt1, f1)) && flags_ok6(nf, flags_shd(left, w, x2, y2, cnt2, f2))
        &&& flags_pub6(nf, flags_shd(left, w, x1, y1, cnt1, f1), flags_shd(left, w, x2, y2, cnt2, f2))
    }),
{
    let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(rcx, 0));
    let sec = if s { wmask(w) } else { 0u8 };
    let nf = shd_nf(w, count, fa, s);
    lemma_shd_some(left, w, x1, y1, cnt1, count);
    lemma_shd_some(left, w, x2, y2, cnt2, count);
    lemma_shd_lt(left, w, x1, y1, cnt1);
    lemma_shd_lt(left, w, x2, y2, cnt2);
    let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
    let wm = wmask(w);
    assert(wm & wm == wm) by (bit_vector);
    if s {
        lemma_lanes_res(sec, w, r1, r2);
    } else {
        assert((p.sec | q.sec) & wmask(w) == 0);
        let (ps, qs, wm2) = (p.sec, q.sec, wmask(w));
        assert(ps & wm2 == 0 && qs & wm2 == 0) by (bit_vector)
            requires (ps | qs) & wm2 == 0;
        lemma_pub_eq(p.sec, w, x1, x2);
        lemma_pub_eq(q.sec, w, y1, y2);
        assert(cnt1 == cnt2);
        assert(r1 == r2);
    }
    lemma_sd_facts(left, w, x1, y1, cnt1, f1);
    lemma_sd_facts(left, w, x2, y2, cnt2, f2);
    lemma_sd_nf_abs(w, count, fa, s, cnt1, f1, flags_shd(left, w, x1, y1, cnt1, f1));
    lemma_sd_nf_abs(w, count, fa, s, cnt2, f2, flags_shd(left, w, x2, y2, cnt2, f2));
    if !s && count_imm(count) is Some && shift_count(w, cnt1) != 0 {
        lemma_sd_eq(left, w, x1, y1, cnt1, f1, f2);
    }
    lemma_sd_pub_abs(w, count, fa, s, cnt1, f1, f2, flags_shd(left, w, x1, y1, cnt1, f1), flags_shd(left, w, x2, y2, cnt2, f2));
}

/// What a double shift's step is, given its reads and write.
#[verifier::spinoff_prover]
pub proof fn lemma_shd_exec(c: Ctx, s: MState, left: bool, w: Width, dst: Opnd, src: Gpr, count: Count, x: u64, rl: Seq<Leak>,
    y: u64, r: u64, t: MState, wl: Seq<Leak>)
    requires read_opnd(s, dst, w, s.rip) == Some((x, rl)), read_opnd(s, Opnd::Reg(src), w, s.rip)->Some_0.0 == y,
        read_opnd(s, Opnd::Reg(src), w, s.rip) is Some, shd_val(left, w, x, y, count_val(s, count)) == Some(r),
        write_opnd(s, dst, w, r, s.rip) == Some((t, wl)),
    ensures exec_instr(c, Instr::Shd { left, w, dst, src, count }, s)
        == Some((sflags(t, flags_shd(left, w, x, y, count_val(s, count), s.flags)), rl + wl)),
{
}

/// One run of SHLD or SHRD.
#[verifier::spinoff_prover]
pub proof fn lemma_shd1(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, nx: u64, left: bool, w: Width, dst: Opnd, src: Gpr,
    count: Count)
    ensures core1_ok(e, f, c, Instr::Shd { left, w, dst, src, count }, a0, s1, nx),
{
    let i = Instr::Shd { left, w, dst, src, count };
    if opnd_ok(e) && desc(e, f, a0, s1) && a0.cmp is None && s1.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some {
        reveal(post_shd);
        lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
        lemma_rd1_saf(e, f, a0, s1, Opnd::Reg(src), w, nx);
        let (p, q) = (rd(e, a0, dst, w, nx)->Some_0, rd(e, a0, Opnd::Reg(src), w, nx)->Some_0);
        let (x, rl) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let y = read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0;
        let cnt = count_val(s1, count);
        assert(shd_defined(w, count));
        lemma_shd_some(left, w, x, y, cnt, count);
        let r = shd_val(left, w, x, y, cnt)->Some_0;
        lemma_shd_lt(left, w, x, y, cnt);
        let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(gpr(a0, Gpr::Rcx).sec, 0));
        let nf = shd_nf(w, count, a0.flags, s);
        let fl = flags_shd(left, w, x, y, cnt, s1.flags);
        lemma_desc_fl(e, f, a0, s1);
        lemma_sd_facts(left, w, x, y, cnt, s1.flags);
        lemma_sd_nf_abs(w, count, a0.flags, s, cnt, s1.flags, fl);
        let v = num(if s { wmask(w) } else { 0u8 }, full_w(w));
        lemma_wr_aflags(e, a0, nf, dst, w, v, nx);
        lemma_wf1(e, f, a0, nf, s1, dst, w, v, r, nx, fl);
        lemma_shd_exec(c, s1, left, w, dst, src, count, x, rl, y, r, write_opnd(s1, dst, w, r, s1.rip)->Some_0.0,
            write_opnd(s1, dst, w, r, s1.rip)->Some_0.1);
    }
}

/// What two runs of a double shift read and what follows.
pub open spec fn sd2_facts(left: bool, w: Width, count: Count, p: AbsVal, q: AbsVal, rcx: u8, fa: Seq<FlagT>, x1: u64, x2: u64,
    y1: u64, y2: u64, s1: MState, s2: MState) -> bool {
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(rcx, 0));
    let sec = if s { wmask(w) } else { 0u8 };
    let nf = shd_nf(w, count, fa, s);
    &&& shd_val(left, w, x1, y1, cnt1) is Some && shd_val(left, w, x2, y2, cnt2) is Some
    &&& lanes_eq(sec, shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0)
    &&& shd_val(left, w, x1, y1, cnt1)->Some_0 < wmod(w) && shd_val(left, w, x2, y2, cnt2)->Some_0 < wmod(w)
    &&& flags_ok6(nf, flags_shd(left, w, x1, y1, cnt1, s1.flags)) && flags_ok6(nf, flags_shd(left, w, x2, y2, cnt2, s2.flags))
    &&& flags_pub6(nf, flags_shd(left, w, x1, y1, cnt1, s1.flags), flags_shd(left, w, x2, y2, cnt2, s2.flags))
}

/// Two runs of a double shift, the value part.
#[verifier::spinoff_prover]
pub proof fn lemma_shd2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, left: bool, w: Width, dst: Opnd, src: Gpr,
    count: Count)
    requires opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, dst, w, nx) is Some, rd(e, a0, Opnd::Reg(src), w, nx) is Some, shd_defined(w, count),
    ensures ({
        let (p, q) = (rd(e, a0, dst, w, nx)->Some_0, rd(e, a0, Opnd::Reg(src), w, nx)->Some_0);
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
        &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
        &&& read_opnd(s1, Opnd::Reg(src), w, s1.rip) is Some && read_opnd(s2, Opnd::Reg(src), w, s2.rip) is Some
        &&& read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1
        &&& val_ok(f, p, x1) && val_ok(f, p, x2)
        &&& sd2_facts(left, w, count, p, q, gpr(a0, Gpr::Rcx).sec, a0.flags, x1, x2, y1, y2, s1, s2)
    }),
{
    lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s2, dst, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s1, Opnd::Reg(src), w, nx);
    lemma_rd1_saf(e, f, a0, s2, Opnd::Reg(src), w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, Opnd::Reg(src), w, nx);
    let (p, q) = (rd(e, a0, dst, w, nx)->Some_0, rd(e, a0, Opnd::Reg(src), w, nx)->Some_0);
    let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
    lemma_desc_fl(e, f, a0, s1);
    lemma_desc_fl(e, f, a0, s2);
    lemma_agree_gpr(e, f, a0, s1, s2, 1);
    lemma_agree_fl(e, f, a0, s1, s2);
    assert(a0.gpr[1] == gpr(a0, Gpr::Rcx));
    lemma_cnt_eq(a0, count, s1, s2);
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    lemma_shd_pure2(left, w, count, p, q, gpr(a0, Gpr::Rcx).sec, x1, x2, y1, y2, cnt1, cnt2, a0.flags, s1.flags, s2.flags);
}

/// Two runs of a double shift: the writes.
#[verifier::spinoff_prover]
pub proof fn lemma_shd2_wr(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, left: bool, w: Width, dst: Opnd,
    src: Gpr, count: Count)
    requires opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_shd(e, a0, w, dst, src, count, nx) is Some,
        ({
            let (p, q) = (rd(e, a0, dst, w, nx)->Some_0, rd(e, a0, Opnd::Reg(src), w, nx)->Some_0);
            let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
            let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
            &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
            &&& val_ok(f, p, x1) && val_ok(f, p, x2)
            &&& sd2_facts(left, w, count, p, q, gpr(a0, Gpr::Rcx).sec, a0.flags, x1, x2, y1, y2, s1, s2)
        }),
    ensures ({
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
        let (fl1, fl2) = (flags_shd(left, w, x1, y1, cnt1, s1.flags), flags_shd(left, w, x2, y2, cnt2, s2.flags));
        let a1 = post_shd(e, a0, w, dst, src, count, nx)->Some_0;
        &&& write_opnd(s1, dst, w, r1, s1.rip) is Some && write_opnd(s2, dst, w, r2, s2.rip) is Some
        &&& write_opnd(s1, dst, w, r1, s1.rip)->Some_0.1 == write_opnd(s2, dst, w, r2, s2.rip)->Some_0.1
        &&& desc(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1))
        &&& desc(e, f, a1, sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
        &&& agree(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1), sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
    }),
{
    reveal(post_shd);
    let (p, q) = (rd(e, a0, dst, w, nx)->Some_0, rd(e, a0, Opnd::Reg(src), w, nx)->Some_0);
    let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
    let (fl1, fl2) = (flags_shd(left, w, x1, y1, cnt1, s1.flags), flags_shd(left, w, x2, y2, cnt2, s2.flags));
    let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(gpr(a0, Gpr::Rcx).sec, 0));
    let nf = shd_nf(w, count, a0.flags, s);
    let v = num(if s { wmask(w) } else { 0u8 }, full_w(w));
    lemma_wr_aflags(e, a0, nf, dst, w, v, nx);
    lemma_wf2(e, f, a0, nf, s1, s2, dst, w, v, r1, r2, nx, fl1, fl2);
}

/// Reads and writes of two runs of a double shift, with the successor's description.
#[verifier::spinoff_prover]
pub proof fn lemma_shd2_rw(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, left: bool, w: Width, dst: Opnd,
    src: Gpr, count: Count)
    requires opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_data(e, Instr::Shd { left, w, dst, src, count }, nx, a0) is Some,
    ensures
        read_opnd(s1, dst, w, s1.rip) is Some, read_opnd(s2, dst, w, s2.rip) is Some,
        read_opnd(s1, Opnd::Reg(src), w, s1.rip) is Some, read_opnd(s2, Opnd::Reg(src), w, s2.rip) is Some,
        read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1,
        ({
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
        let (fl1, fl2) = (flags_shd(left, w, x1, y1, cnt1, s1.flags), flags_shd(left, w, x2, y2, cnt2, s2.flags));
        let a1 = post_data(e, Instr::Shd { left, w, dst, src, count }, nx, a0)->Some_0;
        &&& shd_val(left, w, x1, y1, cnt1) is Some && shd_val(left, w, x2, y2, cnt2) is Some
        &&& write_opnd(s1, dst, w, r1, s1.rip) is Some && write_opnd(s2, dst, w, r2, s2.rip) is Some
        &&& write_opnd(s1, dst, w, r1, s1.rip)->Some_0.1 == write_opnd(s2, dst, w, r2, s2.rip)->Some_0.1
        &&& desc(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1))
        &&& desc(e, f, a1, sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
        &&& agree(e, f, a1, sflags(write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0, fl1), sflags(write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0, fl2))
    }),
{
    reveal(post_shd);
    assert(shd_defined(w, count));
    lemma_shd2_val(e, f, a0, s1, s2, nx, left, w, dst, src, count);
    lemma_shd2_wr(e, f, a0, s1, s2, nx, left, w, dst, src, count);
}

/// Two runs of SHLD or SHRD.
#[verifier::spinoff_prover]
pub proof fn lemma_shd2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, left: bool, w: Width, dst: Opnd,
    src: Gpr, count: Count)
    ensures core2_ok(e, f, c, Instr::Shd { left, w, dst, src, count }, a0, s1, s2, nx),
{
    let i = Instr::Shd { left, w, dst, src, count };
    if opnd_ok(e) && desc(e, f, a0, s1) && desc(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        lemma_shd2_rw(e, f, a0, s1, s2, nx, left, w, dst, src, count);
        lemma_shd2_exec(c, s1, s2, left, w, dst, src, count);
        let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
        let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
        let (t1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
        let (u1, u2) = (sflags(t1, flags_shd(left, w, x1, y1, cnt1, s1.flags)), sflags(t2, flags_shd(left, w, x2, y2, cnt2, s2.flags)));
        lemma_write_rip(s1, dst, w, r1, s1.rip);
        lemma_write_rip(s2, dst, w, r2, s2.rip);
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, u1, u2, rl1 + wl1, rl2 + wl2);
    }
}

/// The two exec results of a double shift, in terms of reads and writes.
#[verifier::spinoff_prover]
pub proof fn lemma_shd2_exec(c: Ctx, s1: MState, s2: MState, left: bool, w: Width, dst: Opnd, src: Gpr, count: Count)
    requires
        read_opnd(s1, dst, w, s1.rip) is Some, read_opnd(s2, dst, w, s2.rip) is Some,
        read_opnd(s1, Opnd::Reg(src), w, s1.rip) is Some, read_opnd(s2, Opnd::Reg(src), w, s2.rip) is Some,
        shd_val(left, w, read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0,
            count_val(s1, count)) is Some,
        shd_val(left, w, read_opnd(s2, dst, w, s2.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0,
            count_val(s2, count)) is Some,
        write_opnd(s1, dst, w, shd_val(left, w, read_opnd(s1, dst, w, s1.rip)->Some_0.0,
            read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, count_val(s1, count))->Some_0, s1.rip) is Some,
        write_opnd(s2, dst, w, shd_val(left, w, read_opnd(s2, dst, w, s2.rip)->Some_0.0,
            read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0, count_val(s2, count))->Some_0, s2.rip) is Some,
    ensures ({
        let i = Instr::Shd { left, w, dst, src, count };
        let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
        let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
        let (t1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
        exec_instr(c, i, s1) == Some((sflags(t1, flags_shd(left, w, x1, y1, cnt1, s1.flags)), rl1 + wl1))
            && exec_instr(c, i, s2) == Some((sflags(t2, flags_shd(left, w, x2, y2, cnt2, s2.flags)), rl2 + wl2))
    }),
{
    let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
    let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
    let (y1, y2) = (read_opnd(s1, Opnd::Reg(src), w, s1.rip)->Some_0.0, read_opnd(s2, Opnd::Reg(src), w, s2.rip)->Some_0.0);
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (r1, r2) = (shd_val(left, w, x1, y1, cnt1)->Some_0, shd_val(left, w, x2, y2, cnt2)->Some_0);
    let (t1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
    let (t2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
    lemma_shd_exec(c, s1, left, w, dst, src, count, x1, rl1, y1, r1, t1, wl1);
    lemma_shd_exec(c, s2, left, w, dst, src, count, x2, rl2, y2, r2, t2, wl2);
}

} // verus!
