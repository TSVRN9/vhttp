//! B3d: shifts, rotates and SHLD/SHRD (`sem_shift::exec_shift`, `judge_post::post_sh`, `post_shd`) are sound.
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, rd, wr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags as aflags;
#[cfg(verus_keep_ghost)]
use crate::seed::wrap;
#[cfg(verus_keep_ghost)]
use crate::sem::{data_operands, exec_instr, Ctx, Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem_shift::{count_val, exec_shift, with_flags as sflags};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_trunc_lanes;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::*;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_math::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, full_w, num, wf, wmask};
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
use vstd::prelude::*;

verus! {

/// The masked count the two runs share.
pub proof fn lemma_cnt_eq(a: AbsSt, count: Count, s1: MState, s2: MState)
    requires wf(a), s1.gpr.len() == 16, s2.gpr.len() == 16, lanes_eq(a.gpr[1].sec, s1.gpr[1], s2.gpr[1]),
    ensures (count is Cl ==> !bit8(a.gpr[1].sec, 0)) ==> count_val(s1, count) == count_val(s2, count),
{
    if count is Cl && !bit8(a.gpr[1].sec, 0) {
        assert(byte_of(s1.gpr[1] as int, 0) == byte_of(s2.gpr[1] as int, 0));
        assert(s1.gpr[1] as nat % 256 == s2.gpr[1] as nat % 256);
    }
}

/// A shift (not a rotate) by a nonzero count defines CF unless the count reaches the width, OF only for 1, and
/// SF, ZF, PF always.
#[verifier::spinoff_prover]
pub proof fn lemma_fl_def_shift(op: Shift, w: Width, x: u64, cnt: nat, f: Flags)
    requires op is Shl || op is Shr || op is Sar, shift_count(w, cnt) != 0, w != Width::W16,
    ensures ({
        let g = flags_shift(op, w, x, cnt, f);
        let t = shift_count(w, cnt);
        &&& g.pf is Some && g.zf is Some && g.sf is Some
        &&& (g.cf is Some) == (op is Sar || t < wbits(w))
        &&& (g.of is Some) == (t == 1)
        &&& g.af is None
    }),
{
}

/// A rotate by a nonzero count keeps the other flags and defines CF, and OF for 1, if CF is defined for RCL/RCR.
#[verifier::spinoff_prover]
pub proof fn lemma_fl_def_rot(op: Shift, w: Width, x: u64, cnt: nat, f: Flags)
    requires op is Rol || op is Ror || op is Rcl || op is Rcr, shift_count(w, cnt) != 0, w != Width::W16,
        (op is Rcl || op is Rcr) ==> f.cf is Some,
    ensures ({
        let g = flags_shift(op, w, x, cnt, f);
        let t = shift_count(w, cnt);
        &&& g.cf is Some && (g.of is Some) == (t == 1)
        &&& g.pf == f.pf && g.af == f.af && g.zf == f.zf && g.sf == f.sf
    }),
{
}

/// What a shift's flags satisfy, as facts about them.
pub open spec fn g_facts(op: Shift, w: Width, cnt: nat, fc: Flags, g: Flags) -> bool {
    let t = shift_count(w, cnt);
    let rc = op is Rcl || op is Rcr;
    &&& t == 0 ==> g == fc
    &&& (t != 0 && (op is Shl || op is Shr || op is Sar)) ==> {
        &&& g.pf is Some && g.zf is Some && g.sf is Some && g.af is None
        &&& (g.cf is Some) == (op is Sar || t < wbits(w))
        &&& (g.of is Some) == (t == 1)
    }
    &&& (t != 0 && !(op is Shl || op is Shr || op is Sar) && (rc ==> fc.cf is Some)) ==> {
        &&& g.cf is Some && (g.of is Some) == (t == 1)
        &&& g.pf == fc.pf && g.af == fc.af && g.zf == fc.zf && g.sf == fc.sf
    }
}

pub proof fn lemma_g_facts(op: Shift, w: Width, x: u64, cnt: nat, fc: Flags)
    requires w != Width::W16,
    ensures g_facts(op, w, cnt, fc, flags_shift(op, w, x, cnt, fc)),
{
    if shift_count(w, cnt) != 0 {
        if op is Shl || op is Shr || op is Sar {
            lemma_fl_def_shift(op, w, x, cnt, fc);
        } else if (op is Rcl || op is Rcr) ==> fc.cf is Some {
            lemma_fl_def_rot(op, w, x, cnt, fc);
        }
    }
}

/// The flags `sh_flags` describes are defined where `g` (any flags with the facts) is.
#[verifier::spinoff_prover]
pub proof fn lemma_nf_abs(op: Shift, w: Width, count: Count, fa: Seq<FlagT>, s: bool, cnt: nat, fc: Flags, g: Flags)
    requires w != Width::W16, flags_ok6(fa, fc), (op is Rcl || op is Rcr) ==> fa[0] !is Undef,
        count_imm(count) is Some ==> cnt == count_imm(count)->Some_0, g_facts(op, w, cnt, fc, g),
    ensures flags_ok6(sh_flags(op, w, count, fa, s), g),
{
    let nf = sh_flags(op, w, count, fa, s);
    assert(nf.len() == 6);
    if let Some(k) = count_imm(count) {
        assert(shift_count(w, cnt) == shift_count(w, k));
    }
}

/// The flags a shift leaves are defined where `sh_flags` says.
pub proof fn lemma_sh_flags_ok(op: Shift, w: Width, count: Count, fa: Seq<FlagT>, s: bool, x: u64, cnt: nat, fc: Flags)
    requires w != Width::W16, flags_ok6(fa, fc), (op is Rcl || op is Rcr) ==> fa[0] !is Undef,
        count_imm(count) is Some ==> cnt == count_imm(count)->Some_0,
    ensures flags_ok6(sh_flags(op, w, count, fa, s), flags_shift(op, w, x, cnt, fc)),
{
    lemma_g_facts(op, w, x, cnt, fc);
    lemma_nf_abs(op, w, count, fa, s, cnt, fc, flags_shift(op, w, x, cnt, fc));
}

/// A shift (not a rotate) by a nonzero count: the flags depend on the operand and count only.
#[verifier::spinoff_prover]
pub proof fn lemma_fl_shift(op: Shift, w: Width, x: u64, cnt: nat, f1: Flags, f2: Flags)
    requires op is Shl || op is Shr || op is Sar, shift_count(w, cnt) != 0,
    ensures flags_shift(op, w, x, cnt, f1) == flags_shift(op, w, x, cnt, f2),
{
}

/// A rotate keeps the other flags, and its CF and OF depend on the operand, count and CF.
#[verifier::spinoff_prover]
pub proof fn lemma_fl_rot(op: Shift, w: Width, x: u64, cnt: nat, f1: Flags, f2: Flags)
    requires op is Rol || op is Ror || op is Rcl || op is Rcr, shift_count(w, cnt) != 0, (op is Rcl || op is Rcr) ==> f1.cf == f2.cf,
    ensures
        flags_shift(op, w, x, cnt, f1).cf == flags_shift(op, w, x, cnt, f2).cf,
        flags_shift(op, w, x, cnt, f1).of == flags_shift(op, w, x, cnt, f2).of,
        flags_shift(op, w, x, cnt, f1).pf == f1.pf, flags_shift(op, w, x, cnt, f1).af == f1.af,
        flags_shift(op, w, x, cnt, f1).zf == f1.zf, flags_shift(op, w, x, cnt, f1).sf == f1.sf,
{
}

/// What two runs' flags satisfy after a shift by one count: as facts about them.
pub open spec fn gp_facts(op: Shift, w: Width, cnt: nat, s: bool, f1: Flags, f2: Flags, g1: Flags, g2: Flags) -> bool {
    let t = shift_count(w, cnt);
    &&& t == 0 ==> g1 == f1 && g2 == f2
    &&& (t != 0 && (op is Shl || op is Shr || op is Sar)) ==> (!s ==> g1 == g2)
    &&& (t != 0 && !(op is Shl || op is Shr || op is Sar)) ==> {
        &&& g1.pf == f1.pf && g1.af == f1.af && g1.zf == f1.zf && g1.sf == f1.sf
        &&& g2.pf == f2.pf && g2.af == f2.af && g2.zf == f2.zf && g2.sf == f2.sf
        &&& (!s ==> g1.cf == g2.cf && g1.of == g2.of)
    }
}

pub proof fn lemma_gp_facts(op: Shift, w: Width, x1: u64, x2: u64, cnt: nat, s: bool, f1: Flags, f2: Flags)
    requires w != Width::W16, !s ==> x1 == x2 && ((op is Rcl || op is Rcr) ==> f1.cf == f2.cf),
    ensures gp_facts(op, w, cnt, s, f1, f2, flags_shift(op, w, x1, cnt, f1), flags_shift(op, w, x2, cnt, f2)),
{
    if shift_count(w, cnt) != 0 {
        if op is Shl || op is Shr || op is Sar {
            if !s {
                lemma_fl_shift(op, w, x1, cnt, f1, f2);
            }
        } else if !s {
            lemma_fl_rot(op, w, x1, cnt, f1, f2);
        }
    }
}

/// What `sh_flags` marks public agrees, given the facts.
#[verifier::spinoff_prover]
pub proof fn lemma_np_abs(op: Shift, w: Width, count: Count, fa: Seq<FlagT>, s: bool, cnt: nat, f1: Flags, f2: Flags,
    g1: Flags, g2: Flags)
    requires w != Width::W16, fa.len() == 6, flags_pub6(fa, f1, f2), count_imm(count) is Some ==> cnt == count_imm(count)->Some_0,
        count_imm(count) is Some ==> gp_facts(op, w, cnt, s, f1, f2, g1, g2),
    ensures flags_pub6(sh_flags(op, w, count, fa, s), g1, g2),
{
    if let Some(k) = count_imm(count) {
        assert(shift_count(w, cnt) == shift_count(w, k));
    }
}

/// What `sh_flags` marks public agrees between two runs whose operands do.
pub proof fn lemma_sh_flags_pub(op: Shift, w: Width, count: Count, fa: Seq<FlagT>, s: bool, x1: u64, x2: u64, cnt1: nat,
    cnt2: nat, f1: Flags, f2: Flags)
    requires w != Width::W16, fa.len() == 6, flags_pub6(fa, f1, f2),
        !s ==> x1 == x2 && cnt1 == cnt2 && ((op is Rcl || op is Rcr) ==> f1.cf == f2.cf),
        count_imm(count) is Some ==> cnt1 == count_imm(count)->Some_0 && cnt2 == count_imm(count)->Some_0,
    ensures flags_pub6(sh_flags(op, w, count, fa, s), flags_shift(op, w, x1, cnt1, f1), flags_shift(op, w, x2, cnt2, f2)),
{
    if count_imm(count) is Some {
        lemma_gp_facts(op, w, x1, x2, cnt1, s, f1, f2);
        lemma_np_abs(op, w, count, fa, s, cnt1, f1, f2, flags_shift(op, w, x1, cnt1, f1), flags_shift(op, w, x2, cnt1, f2));
    } else {
        lemma_np_abs(op, w, count, fa, s, cnt1, f1, f2, flags_shift(op, w, x1, cnt1, f1), flags_shift(op, w, x2, cnt2, f2));
    }
}

/// The result lanes of a shift: `sh_sec` covers every lane two runs' results may differ in.
#[verifier::spinoff_prover]
pub proof fn lemma_sh_lanes(op: Shift, w: Width, count: Count, psec: u8, cs: bool, x1: u64, x2: u64, cnt1: nat, cnt2: nat,
    cf1: bool, cf2: bool)
    requires w != Width::W16, x1 < wmod(w), x2 < wmod(w), lanes_eq(psec, x1, x2),
        !cs ==> cnt1 == cnt2 && ((op is Rcl || op is Rcr) ==> cf1 == cf2),
        count_imm(count) is Some ==> cnt1 == count_imm(count)->Some_0 && cnt2 == count_imm(count)->Some_0,
    ensures lanes_eq(sh_sec(op, w, psec, count, cs), shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2)),
{
    lemma_wmod_p2(w);
    lemma_shift_lt(op, w, x1, cnt1, cf1);
    lemma_shift_lt(op, w, x2, cnt2, cf2);
    let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
    let m = psec & wmask(w);
    let sec = sh_sec(op, w, psec, count, cs);
    let wm = wmask(w);
    assert(wm & wm == wm) by (bit_vector);
    lemma_trunc_lanes(psec, x1, x2, w);
    assert((x1 as nat % wmod(w)) as u64 == x1 && (x2 as nat % wmod(w)) as u64 == x2) by {
        vstd::arithmetic::div_mod::lemma_small_mod(x1 as nat, wmod(w));
        vstd::arithmetic::div_mod::lemma_small_mod(x2 as nat, wmod(w));
    }
    let shape = count_imm(count) is Some && !cs && (op is Shl || op is Shr);
    if shape {
        let t = shift_count(w, count_imm(count)->Some_0);
        assert(t < 64);
        assert(shift_count(w, cnt1) == t && shift_count(w, cnt2) == t);
        if op is Shl {
            lemma_shl_lanes(m, w, x1, x2, t);
        } else {
            lemma_shr_lanes(m, w, x1, x2, t);
        }
    } else if sec == wm {
        lemma_lanes_res(sec, w, r1, r2);
    } else {
        assert(m == 0 && !cs);
        lemma_pub_eq(psec, w, x1, x2);
        assert(r1 == r2);
    }
}

/// `sh_range` holds of a shift of any `w`-wide value `p` describes (DOM-SHIFT).
#[verifier::spinoff_prover]
pub proof fn lemma_sh_range(f: Frame, op: Shift, w: Width, p: AbsVal, count: Count, x: u64, cnt: nat, cf: bool, sec: u8)
    requires w != Width::W16, (x as int) < wmod(w), val_ok(f, p, x), count_imm(count) matches Some(k) ==> cnt == k,
    ensures val_ok(f, num(sec, sh_range(op, w, p, count)), shift_val(op, w, x, cnt, cf)),
{
    lemma_shift_lt(op, w, x, cnt, cf);
    let r = shift_val(op, w, x, cnt, cf);
    if let Some(k) = count_imm(count) {
        let t = shift_count(w, k);
        let d = vstd::arithmetic::power2::pow2(t) as int;
        let (lo, hi) = (p.range.lo as int, p.range.hi as int);
        let m = wmod(w) as int;
        if p.kind is Num && 0 <= lo && lo <= hi && hi < m {
            vstd::arithmetic::power2::lemma_pow2_pos(t);
            vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
            assert(lo <= x <= hi);
            match op {
                Shift::Shl => if hi < m / d {
                    lemma_mul_below(x as int, hi, d, m);
                    lemma_mul_below(lo, hi, d, m);
                    vstd::arithmetic::mul::lemma_mul_inequality(lo, x as int, d);
                    vstd::arithmetic::div_mod::lemma_small_mod((x * d) as nat, wmod(w));
                    assert(r as int == x * d);
                },
                Shift::Shr | Shift::Sar => if op is Shr || hi < m / 2 {
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(lo, x as int, d);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(x as int, hi, d);
                    vstd::arithmetic::div_mod::lemma_div_nonincreasing(x as int, d);
                    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x as int, d);
                    if op is Sar {
                        assert(crate::sem_core::sx(w, x as nat) == x as int);
                        vstd::arithmetic::div_mod::lemma_small_mod((x as int / d) as nat, wmod(w));
                    }
                    assert(r as int == x as int / d);
                },
                _ => {},
            }
        }
    }
}

/// One run of a shift or rotate.
#[verifier::spinoff_prover]
pub proof fn lemma_sh1(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, nx: u64, op: Shift, w: Width, dst: Opnd, count: Count)
    ensures core1_ok(e, f, c, Instr::Sh { op, w, dst, count }, a0, s1, nx),
{
    let i = Instr::Sh { op, w, dst, count };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && a0.cmp is None && s1.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some {
        reveal(post_sh);
        let rc = op is Rcl || op is Rcr;
        lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
        let p = rd(e, a0, dst, w, nx)->Some_0;
        let (x, rl) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        assert(flag_ok(a0.flags[0], flag_at(s1.flags, 0)));
        let cnt = count_val(s1, count);
        let cf = s1.flags.cf == Some(true);
        let r = shift_val(op, w, x, cnt, cf);
        lemma_shift_lt(op, w, x, cnt, cf);
        let cs = (count is Cl && bit8(gpr(a0, Gpr::Rcx).sec, 0)) || (rc && a0.flags[0] is Sec);
        let sec = sh_sec(op, w, p.sec, count, cs);
        let s = p.sec & wmask(w) != 0 || cs;
        let nf = sh_flags(op, w, count, a0.flags, s);
        let fl = flags_shift(op, w, x, cnt, s1.flags);
        assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] a0.flags[k], flag_at(s1.flags, k)) by {}
        lemma_sh_flags_ok(op, w, count, a0.flags, s, x, cnt, s1.flags);
        let v = num(sec, sh_range(op, w, p, count));
        lemma_sh_range(f, op, w, p, count, x, cnt, cf, sec);
        lemma_wr_aflags(e, a0, nf, dst, w, v, nx);
        lemma_wf1(e, f, a0, nf, s1, dst, w, v, r, nx, fl);
    }
}

/// The value-level facts of two runs of a shift: no state in sight.
#[verifier::spinoff_prover]
pub proof fn lemma_sh_pure2(op: Shift, w: Width, count: Count, p: AbsVal, rcx: u8, x1: u64, x2: u64, cnt1: nat, cnt2: nat,
    cf1: bool, cf2: bool, fa: Seq<FlagT>, f1: Flags, f2: Flags)
    requires w != Width::W16, x1 < wmod(w), x2 < wmod(w), lanes_eq(p.sec, x1, x2), flags_ok6(fa, f1), flags_ok6(fa, f2),
        flags_pub6(fa, f1, f2), (op is Rcl || op is Rcr) ==> fa[0] !is Undef,
        count_imm(count) is Some ==> cnt1 == count_imm(count)->Some_0 && cnt2 == count_imm(count)->Some_0,
        (count is Cl && !bit8(rcx, 0)) ==> cnt1 == cnt2,
        (op is Rcl || op is Rcr) && fa[0] is Pub ==> cf1 == cf2, cf1 == (f1.cf == Some(true)), cf2 == (f2.cf == Some(true)),
    ensures ({
        let rc = op is Rcl || op is Rcr;
        let cs = (count is Cl && bit8(rcx, 0)) || (rc && fa[0] is Sec);
        let sec = sh_sec(op, w, p.sec, count, cs);
        let s = p.sec & wmask(w) != 0 || cs;
        let nf = sh_flags(op, w, count, fa, s);
        let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
        &&& lanes_eq(sec, r1, r2) && r1 < wmod(w) && r2 < wmod(w)
        &&& flags_ok6(nf, flags_shift(op, w, x1, cnt1, f1)) && flags_ok6(nf, flags_shift(op, w, x2, cnt2, f2))
        &&& flags_pub6(nf, flags_shift(op, w, x1, cnt1, f1), flags_shift(op, w, x2, cnt2, f2))
        &&& (p.sec & wmask(w) == 0 ==> x1 == x2)
    }),
{
    let rc = op is Rcl || op is Rcr;
    let cs = (count is Cl && bit8(rcx, 0)) || (rc && fa[0] is Sec);
    let s = p.sec & wmask(w) != 0 || cs;
    lemma_sh_lanes(op, w, count, p.sec, cs, x1, x2, cnt1, cnt2, cf1, cf2);
    lemma_shift_lt(op, w, x1, cnt1, cf1);
    lemma_shift_lt(op, w, x2, cnt2, cf2);
    if p.sec & wmask(w) == 0 {
        lemma_pub_eq(p.sec, w, x1, x2);
    }
    lemma_sh_flags_pub(op, w, count, fa, s, x1, x2, cnt1, cnt2, f1, f2);
    lemma_sh_flags_ok(op, w, count, fa, s, x1, cnt1, f1);
    lemma_sh_flags_ok(op, w, count, fa, s, x2, cnt2, f2);
}

/// The step of a shift, given its read and write.
#[verifier::spinoff_prover]
pub proof fn lemma_sh_exec(c: Ctx, s: MState, op: Shift, w: Width, dst: Opnd, count: Count, x: u64, rl: Seq<crate::sem::Leak>, t: MState,
    wl: Seq<crate::sem::Leak>)
    requires read_opnd(s, dst, w, s.rip) == Some((x, rl)),
        write_opnd(s, dst, w, shift_val(op, w, x, count_val(s, count), s.flags.cf == Some(true)), s.rip) == Some((t, wl)),
        (op is Rcl || op is Rcr) ==> s.flags.cf is Some,
    ensures exec_instr(c, Instr::Sh { op, w, dst, count }, s)
        == Some((sflags(t, flags_shift(op, w, x, count_val(s, count), s.flags)), rl + wl)),
{
}

/// What two runs of a shift read and what follows from it: the values, lanes and flags of the result.
pub open spec fn sh2_facts(op: Shift, w: Width, count: Count, p: AbsVal, rcx: u8, fa: Seq<FlagT>, x1: u64, x2: u64,
    s1: MState, s2: MState) -> bool {
    let rc = op is Rcl || op is Rcr;
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (cf1, cf2) = (s1.flags.cf == Some(true), s2.flags.cf == Some(true));
    let cs = (count is Cl && bit8(rcx, 0)) || (rc && fa[0] is Sec);
    let sec = sh_sec(op, w, p.sec, count, cs);
    let s = p.sec & wmask(w) != 0 || cs;
    let nf = sh_flags(op, w, count, fa, s);
    let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
    &&& lanes_eq(sec, r1, r2) && r1 < wmod(w) && r2 < wmod(w)
    &&& flags_ok6(nf, flags_shift(op, w, x1, cnt1, s1.flags)) && flags_ok6(nf, flags_shift(op, w, x2, cnt2, s2.flags))
    &&& flags_pub6(nf, flags_shift(op, w, x1, cnt1, s1.flags), flags_shift(op, w, x2, cnt2, s2.flags))
    &&& (p.sec & wmask(w) == 0 ==> x1 == x2)
}

/// `lemma_sh2_val`'s reads of the destination (split from it for its rlimit).
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_reads(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, w: Width, dst: Opnd)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, dst, w, nx) is Some,
    ensures ({
        let p = rd(e, a0, dst, w, nx)->Some_0;
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
        &&& read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1
        &&& val_ok(f, p, x1) && val_ok(f, p, x2) && x1 < wmod(w) && x2 < wmod(w) && lanes_eq(p.sec, x1, x2)
    }),
{
    lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s2, dst, w, nx);
    lemma_rd2_saf(e, f, a0, s1, s2, dst, w, nx);
}

/// Two runs of a shift, the value part.
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_val(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Shift, w: Width, dst: Opnd,
    count: Count)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), s1.rip == wrap(f.b + nx),
        s2.rip == wrap(f.b + nx), rd(e, a0, dst, w, nx) is Some, (op is Rcl || op is Rcr) ==> a0.flags[0] !is Undef,
    ensures ({
        let p = rd(e, a0, dst, w, nx)->Some_0;
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
        &&& read_opnd(s1, dst, w, s1.rip)->Some_0.1 == read_opnd(s2, dst, w, s2.rip)->Some_0.1
        &&& val_ok(f, p, x1) && val_ok(f, p, x2)
        &&& sh2_facts(op, w, count, p, gpr(a0, Gpr::Rcx).sec, a0.flags, x1, x2, s1, s2)
        &&& (op is Rcl || op is Rcr) ==> s1.flags.cf is Some && s2.flags.cf is Some
        &&& (count is Cl ==> !bit8(gpr(a0, Gpr::Rcx).sec, 0)) ==> count_val(s1, count) == count_val(s2, count)
    }),
{
    lemma_sh2_reads(e, f, a0, s1, s2, nx, w, dst);
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
    let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
    lemma_sh2_env(e, f, a0, s1, s2);
    lemma_sh2_tail(a0, s1, s2, op, w, count, p, x1, x2);
}

/// What `lemma_sh2_tail` reads of the two runs' descriptions (split from it for its rlimit).
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_env(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState)
    requires desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2),
    ensures wf(a0), a0.gpr.len() == 16, s1.gpr.len() == 16, s2.gpr.len() == 16, flags_ok6(a0.flags, s1.flags),
        flags_ok6(a0.flags, s2.flags), flags_pub6(a0.flags, s1.flags, s2.flags), lanes_eq(a0.gpr[1].sec, s1.gpr[1], s2.gpr[1]),
        a0.gpr[1] == gpr(a0, Gpr::Rcx),
{
    lemma_desc_fl(e, f, a0, s1);
    lemma_desc_fl(e, f, a0, s2);
    lemma_agree_gpr(e, f, a0, s1, s2, 1);
    lemma_agree_fl(e, f, a0, s1, s2);
    assert(a0.gpr[1] == gpr(a0, Gpr::Rcx));
}

/// `lemma_sh2_val`'s flags and count part, on the values read (split from it for its rlimit).
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_tail(a0: AbsSt, s1: MState, s2: MState, op: Shift, w: Width, count: Count, p: AbsVal, x1: u64, x2: u64)
    requires wf(a0), a0.gpr.len() == 16, s1.gpr.len() == 16, s2.gpr.len() == 16, flags_ok6(a0.flags, s1.flags),
        flags_ok6(a0.flags, s2.flags), flags_pub6(a0.flags, s1.flags, s2.flags), lanes_eq(a0.gpr[1].sec, s1.gpr[1], s2.gpr[1]),
        a0.gpr[1] == gpr(a0, Gpr::Rcx), w != Width::W16, x1 < wmod(w), x2 < wmod(w),
        lanes_eq(p.sec, x1, x2), (op is Rcl || op is Rcr) ==> a0.flags[0] !is Undef,
    ensures
        sh2_facts(op, w, count, p, gpr(a0, Gpr::Rcx).sec, a0.flags, x1, x2, s1, s2),
        (op is Rcl || op is Rcr) ==> s1.flags.cf is Some && s2.flags.cf is Some,
        (count is Cl ==> !bit8(gpr(a0, Gpr::Rcx).sec, 0)) ==> count_val(s1, count) == count_val(s2, count),
{
    lemma_cnt_eq(a0, count, s1, s2);
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (cf1, cf2) = (s1.flags.cf == Some(true), s2.flags.cf == Some(true));
    lemma_sh_pure2(op, w, count, p, gpr(a0, Gpr::Rcx).sec, x1, x2, cnt1, cnt2, cf1, cf2, a0.flags, s1.flags, s2.flags);
}

/// What two runs of a shift leave: described, related, with equal events.
pub open spec fn sh2_post(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Shift, w: Width, dst: Opnd,
    count: Count, x1: u64, x2: u64, wl1: Seq<crate::sem::Leak>, wl2: Seq<crate::sem::Leak>, t1: MState, t2: MState) -> bool {
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let rc = op is Rcl || op is Rcr;
    let cs = (count is Cl && bit8(gpr(a0, Gpr::Rcx).sec, 0)) || (rc && a0.flags[0] is Sec);
    let s = p.sec & wmask(w) != 0 || cs;
    let nf = sh_flags(op, w, count, a0.flags, s);
    let a1 = post_sh(e, a0, op, w, dst, count, nx)->Some_0;
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (fl1, fl2) = (flags_shift(op, w, x1, cnt1, s1.flags), flags_shift(op, w, x2, cnt2, s2.flags));
    &&& wl1 == wl2
    &&& desc(e, f, a1, sflags(t1, fl1)) && desc(e, f, a1, sflags(t2, fl2)) && agree(e, f, a1, sflags(t1, fl1), sflags(t2, fl2))
}

/// Two runs of a shift: both results lie in the written value's range (split out of `lemma_sh2_wr` for rlimit).
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_ranges(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Shift, w: Width, dst: Opnd,
    count: Count, sec: u8)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx),
        post_sh(e, a0, op, w, dst, count, nx) is Some,
    ensures ({
        let p = rd(e, a0, dst, w, nx)->Some_0;
        let v = num(sec, sh_range(op, w, p, count));
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        &&& val_ok(f, v, shift_val(op, w, x1, count_val(s1, count), s1.flags.cf == Some(true)))
        &&& val_ok(f, v, shift_val(op, w, x2, count_val(s2, count), s2.flags.cf == Some(true)))
    }),
{
    reveal(post_sh);
    let p = rd(e, a0, dst, w, nx)->Some_0;
    lemma_rd1_saf(e, f, a0, s1, dst, w, nx);
    lemma_rd1_saf(e, f, a0, s2, dst, w, nx);
    let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
    lemma_sh_range(f, op, w, p, count, x1, count_val(s1, count), s1.flags.cf == Some(true), sec);
    lemma_sh_range(f, op, w, p, count, x2, count_val(s2, count), s2.flags.cf == Some(true), sec);
}

/// Two runs of a shift: the writes.
#[verifier::spinoff_prover]
pub proof fn lemma_sh2_wr(e: Env, f: Frame, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Shift, w: Width, dst: Opnd,
    count: Count)
    requires rel_ok(e, f, a0, s1), rel_ok(e, f, a0, s2), opnd_ok(e), desc(e, f, a0, s1), desc(e, f, a0, s2), agree(e, f, a0, s1, s2), a0.cmp is None,
        s1.rip == wrap(f.b + nx), s2.rip == wrap(f.b + nx), post_sh(e, a0, op, w, dst, count, nx) is Some,
        ({
            let p = rd(e, a0, dst, w, nx)->Some_0;
            let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
            &&& read_opnd(s1, dst, w, s1.rip) is Some && read_opnd(s2, dst, w, s2.rip) is Some
            &&& val_ok(f, p, x1) && val_ok(f, p, x2)
            &&& sh2_facts(op, w, count, p, gpr(a0, Gpr::Rcx).sec, a0.flags, x1, x2, s1, s2)
        }),
    ensures ({
        let (x1, x2) = (read_opnd(s1, dst, w, s1.rip)->Some_0.0, read_opnd(s2, dst, w, s2.rip)->Some_0.0);
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (cf1, cf2) = (s1.flags.cf == Some(true), s2.flags.cf == Some(true));
        let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
        &&& write_opnd(s1, dst, w, r1, s1.rip) is Some && write_opnd(s2, dst, w, r2, s2.rip) is Some
        &&& sh2_post(e, f, a0, s1, s2, nx, op, w, dst, count, x1, x2, write_opnd(s1, dst, w, r1, s1.rip)->Some_0.1,
            write_opnd(s2, dst, w, r2, s2.rip)->Some_0.1, write_opnd(s1, dst, w, r1, s1.rip)->Some_0.0,
            write_opnd(s2, dst, w, r2, s2.rip)->Some_0.0)
    }),
{
    reveal(post_sh);
    let rc = op is Rcl || op is Rcr;
    let p = rd(e, a0, dst, w, nx)->Some_0;
    let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
    let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
    let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
    let (cf1, cf2) = (s1.flags.cf == Some(true), s2.flags.cf == Some(true));
    let cs = (count is Cl && bit8(gpr(a0, Gpr::Rcx).sec, 0)) || (rc && a0.flags[0] is Sec);
    let sec = sh_sec(op, w, p.sec, count, cs);
    let s = p.sec & wmask(w) != 0 || cs;
    let nf = sh_flags(op, w, count, a0.flags, s);
    let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
    let (fl1, fl2) = (flags_shift(op, w, x1, cnt1, s1.flags), flags_shift(op, w, x2, cnt2, s2.flags));
    let v = num(sec, sh_range(op, w, p, count));
    lemma_sh2_ranges(e, f, a0, s1, s2, nx, op, w, dst, count, sec);
    lemma_wr_aflags(e, a0, nf, dst, w, v, nx);
    lemma_wf2(e, f, a0, nf, s1, s2, dst, w, v, r1, r2, nx, fl1, fl2);
}

/// Two runs of a shift or rotate.
#[verifier::spinoff_prover]
pub proof fn lemma_sh2(e: Env, f: Frame, c: Ctx, a0: AbsSt, s1: MState, s2: MState, nx: u64, op: Shift, w: Width, dst: Opnd,
    count: Count)
    ensures core2_ok(e, f, c, Instr::Sh { op, w, dst, count }, a0, s1, s2, nx),
{
    let i = Instr::Sh { op, w, dst, count };
    if opnd_ok(e) && desc(e, f, a0, s1) && rel_ok(e, f, a0, s1) && desc(e, f, a0, s2) && rel_ok(e, f, a0, s2) && agree(e, f, a0, s1, s2) && a0.cmp is None
        && s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx) && post_data(e, i, nx, a0) is Some && vt_ok(e, a0, i, nx) {
        reveal(post_sh);
        lemma_sh2_val(e, f, a0, s1, s2, nx, op, w, dst, count);
        lemma_sh2_wr(e, f, a0, s1, s2, nx, op, w, dst, count);
        let (x1, rl1) = read_opnd(s1, dst, w, s1.rip)->Some_0;
        let (x2, rl2) = read_opnd(s2, dst, w, s2.rip)->Some_0;
        let (cnt1, cnt2) = (count_val(s1, count), count_val(s2, count));
        let (cf1, cf2) = (s1.flags.cf == Some(true), s2.flags.cf == Some(true));
        let (r1, r2) = (shift_val(op, w, x1, cnt1, cf1), shift_val(op, w, x2, cnt2, cf2));
        let (t1, wl1) = write_opnd(s1, dst, w, r1, s1.rip)->Some_0;
        let (t2, wl2) = write_opnd(s2, dst, w, r2, s2.rip)->Some_0;
        lemma_sh_exec(c, s1, op, w, dst, count, x1, rl1, t1, wl1);
        lemma_sh_exec(c, s2, op, w, dst, count, x2, rl2, t2, wl2);
        lemma_write_rip(s1, dst, w, r1, s1.rip);
        lemma_write_rip(s2, dst, w, r2, s2.rip);
        if !doit(i) {
            assert(rd(e, a0, dst, w, nx)->Some_0.sec & wmask(w) == 0);
            assert(count is Cl ==> !bit8(gpr(a0, Gpr::Rcx).sec, 0));
            assert(data_operands(i, s1) == data_operands(i, s2));
        }
        let (g1, g2) = (flags_shift(op, w, x1, cnt1, s1.flags), flags_shift(op, w, x2, cnt2, s2.flags));
        lemma_core2_fin(e, f, c, i, a0, s1, s2, nx, sflags(t1, g1), sflags(t2, g2), rl1 + wl1, rl2 + wl2);
    }
}

} // verus!
