//! The SSE instructions' steps (B3e): for a pair of runs related at `a`, `sem_sse::exec_sse` of each does not
//! fault, leaves a state `judge_sse::post_sse` describes, and the two runs leak the same events and stay related.
//! One run is the pair `(s, s)`.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{aligned, mem16, post_sse, set_xmm as aset_xmm, sse_mask, src16, ps_mask};
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_byte_trunc;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_pow256_pos;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, le_bytes, mapped, writable};
#[cfg(verus_keep_ghost)]
use crate::sem_sse::{exec_sse, set_xmm as cset_xmm, sse_src, sse_val, ps_val};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_sse_lane::*;
#[cfg(verus_keep_ghost)]
use crate::sound_sse_mem::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
use vstd::prelude::*;

verus! {

/// One run's result: no fault, the state described.
pub open spec fn r1(e: Env, f: Frame, a1: AbsSt, r: Option<(MState, Seq<Leak>)>) -> bool {
    match r { Some((t, _)) => desc(e, f, a1, t), None => false }
}

/// Two runs' results: no fault, the same events, related states.
pub open spec fn r2(e: Env, f: Frame, a1: AbsSt, r: Option<(MState, Seq<Leak>)>, q: Option<(MState, Seq<Leak>)>) -> bool {
    match (r, q) { (Some((t1, l1)), Some((t2, l2))) => l1 == l2 && agree(e, f, a1, t1, t2), _ => false }
}

/// The claim of a pair lemma.
pub open spec fn rr(e: Env, f: Frame, a1: AbsSt, s1: MState, s2: MState, i: Instr, ctx: Ctx) -> bool {
    &&& r1(e, f, a1, exec_sse(ctx, i, s1)) && r1(e, f, a1, exec_sse(ctx, i, s2))
    &&& r2(e, f, a1, exec_sse(ctx, i, s1), exec_sse(ctx, i, s2))
}

/// A pair of related runs, both about to run the instruction whose successor is image offset `nx`.
pub open spec fn pr(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64) -> bool {
    pr0(e, f, a, s1, s2, nx) && a.cmp is None
}

/// `pr` without the flags' origin.
pub open spec fn pr0(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64) -> bool {
    &&& desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2)
    &&& s1.rip == wrap(f.b + nx) && s2.rip == wrap(f.b + nx)
}

/// A 128-bit source reads, in two related runs, the same events and lanes `src16` calls public.
#[verifier::spinoff_prover]
pub proof fn lemma_src_pair(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, src: Opnd, al: bool)
    requires pr(e, f, a, s1, s2, nx), src16(e, a, src, al, nx) is Some,
    ensures
        sse_src(s1, src, al) is Some, sse_src(s2, src, al) is Some,
        sse_src(s1, src, al)->Some_0.1 == sse_src(s2, src, al)->Some_0.1,
        lanes16_eq(src16(e, a, src, al, nx)->Some_0, sse_src(s1, src, al)->Some_0.0, sse_src(s2, src, al)->Some_0.0),
{
    match src {
        Opnd::Xmm(y) => {
            assert(lanes16_eq(a.xmm[y as int], s1.xmm[y as int], s2.xmm[y as int]));
        },
        Opnd::Mem(m) => {
            let (r, rg) = acc(e, a, m, nx, 16, false)->Some_0;
            lemma_load_lanes(e, f, a, s1, s2, m, nx, 16);
            let x = ea(s1, m, wrap(f.b + nx));
            if al {
                lemma_acc_aligned(e, f, a, s1, m, nx, 16, false);
            }
        },
        _ => {},
    }
}

/// The register-register and memory-source forms (every SSE op `exec_sse` leaves to `sse_val`).
#[verifier::spinoff_prover]
pub proof fn lemma_op_gen(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, op: Sse, ps: PsKind,
    dst: Opnd, src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, op, ps, dst, src, imm, nx) is Some,
        !(op is Movd || op is Movq || op is Movaps || op is Movdqa || op is Movups || op is Movdqu || op is Movupd
            || op is Movsd || op is Pinsrw || op is Pmovmskb || op is PsImm),
    ensures rr(e, f, post_sse(e, a, op, ps, dst, src, imm, nx)->Some_0, s1, s2, Instr::Sse { op, ps, dst, src, imm }, ctx),
{
    reveal(post_sse);
    if let Opnd::Xmm(x) = dst {
        assert(x < 16);
        lemma_src_pair(e, f, a, s1, s2, nx, src, true);
        let sm = src16(e, a, src, true, nx)->Some_0;
        let (v1, l1) = sse_src(s1, src, true)->Some_0;
        let (v2, l2) = sse_src(s2, src, true)->Some_0;
        let same = src == dst;
        let dm = a.xmm[x as int];
        assert(lanes16_eq(dm, s1.xmm[x as int], s2.xmm[x as int]));
        if same {
            assert(src == Opnd::Xmm(x));
        }
        lemma_sse_lanes(op, s1.xmm[x as int], s2.xmm[x as int], v1, v2, dm, sm, imm, same);
        let m = sse_mask(op, dm, sm, imm, same)->Some_0;
        let (w1, w2) = (sse_val(op, s1.xmm[x as int], v1, imm)->Some_0, sse_val(op, s2.xmm[x as int], v2, imm)->Some_0);
        lemma_xmm_desc(e, f, a, s1, x, m, w1);
        lemma_xmm_desc(e, f, a, s2, x, m, w2);
        lemma_xmm_agree(e, f, a, s1, s2, x, m, w1, w2);
    } else {
        assert(false);
    }
}

/// PSLL*/PSRL*/PSRA*/PSLLDQ/PSRLDQ by an immediate.
#[verifier::spinoff_prover]
pub proof fn lemma_op_psimm(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, ps: PsKind, dst: Opnd,
    src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, Sse::PsImm, ps, dst, src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, Sse::PsImm, ps, dst, src, imm, nx)->Some_0, s1, s2,
        Instr::Sse { op: Sse::PsImm, ps, dst, src, imm }, ctx),
{
    reveal(post_sse);
    if let Opnd::Xmm(x) = dst {
        let dm = a.xmm[x as int];
        assert(lanes16_eq(dm, s1.xmm[x as int], s2.xmm[x as int]));
        lemma_ps_lanes(ps, s1.xmm[x as int], s2.xmm[x as int], dm, imm as nat);
        let m = ps_mask(ps, dm, imm as int)->Some_0;
        let (w1, w2) = (ps_val(ps, s1.xmm[x as int], imm as nat)->Some_0, ps_val(ps, s2.xmm[x as int], imm as nat)->Some_0);
        lemma_xmm_desc(e, f, a, s1, x, m, w1);
        lemma_xmm_desc(e, f, a, s2, x, m, w2);
        lemma_xmm_agree(e, f, a, s1, s2, x, m, w1, w2);
    } else {
        assert(false);
    }
}

/// MOVD/MOVQ (`n` = 4 or 8) into an XMM register.
#[verifier::spinoff_prover]
pub proof fn lemma_op_movgx_in(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, op: Sse, ps: PsKind,
    x: u8, src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), op is Movd || op is Movq,
        post_sse(e, a, op, ps, Opnd::Xmm(x), src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, op, ps, Opnd::Xmm(x), src, imm, nx)->Some_0, s1, s2,
        Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm }, ctx),
{
    reveal(post_sse);
    let n: nat = if op is Movd { 4 } else { 8 };
    assert(x < 16);
    match src {
        Opnd::Xmm(y) => {
            let ym = a.xmm[y as int];
            assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
            lemma_xlow_lanes(ym, s1.xmm[y as int], s2.xmm[y as int], n);
            let m = ym & low16(n);
            lemma_xmm_desc(e, f, a, s1, x, m, (s1.xmm[y as int] as nat % pow2(8 * n)) as u128);
            lemma_xmm_desc(e, f, a, s2, x, m, (s2.xmm[y as int] as nat % pow2(8 * n)) as u128);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, (s1.xmm[y as int] as nat % pow2(8 * n)) as u128, (s2.xmm[y as int] as nat % pow2(8 * n)) as u128);
        },
        Opnd::Reg(r) => {
            crate::seed_wit::lemma_gpr_of(r);
            let i = gpr_index(r) as int;
            assert(lanes_eq(a.gpr[i].sec, s1.gpr[i], s2.gpr[i]));
            lemma_gpr_xmm_lanes(gpr(a, r).sec, s1.gpr[i], s2.gpr[i], n);
            let m = (gpr(a, r).sec as u16) & low16(n);
            let (v1, v2) = ((s1.gpr[i] as nat % pow2(8 * n)) as u128, (s2.gpr[i] as nat % pow2(8 * n)) as u128);
            lemma_xmm_desc(e, f, a, s1, x, m, v1);
            lemma_xmm_desc(e, f, a, s2, x, m, v2);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, v1, v2);
        },
        Opnd::Mem(mm) => {
            let (r, rg) = acc(e, a, mm, nx, n, false)->Some_0;
            lemma_load_lanes(e, f, a, s1, s2, mm, nx, n);
            let xa = ea(s1, mm, wrap(f.b + nx));
            let m = mem16(a, r, rg, n);
            let (v1, v2) = (le_bytes(s1.mem, xa, n) as u128, le_bytes(s2.mem, xa, n) as u128);
            lemma_xmm_desc(e, f, a, s1, x, m, v1);
            lemma_xmm_desc(e, f, a, s2, x, m, v2);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, v1, v2);
        },
        _ => { assert(false); },
    }
}

/// MOVD/MOVQ out of an XMM register into a register or memory.
#[verifier::spinoff_prover]
pub proof fn lemma_op_movgx_out(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, op: Sse, ps: PsKind,
    dst: Opnd, y: u8, imm: u8)
    requires pr(e, f, a, s1, s2, nx), op is Movd || op is Movq, !(dst is Xmm),
        post_sse(e, a, op, ps, dst, Opnd::Xmm(y), imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, op, ps, dst, Opnd::Xmm(y), imm, nx)->Some_0, s1, s2,
        Instr::Sse { op, ps, dst, src: Opnd::Xmm(y), imm }, ctx),
{
    reveal(post_sse);
    let n: nat = if op is Movd { 4 } else { 8 };
    let w = if op is Movd { Width::W4 } else { Width::W8 };
    assert(y < 16);
    let ym = a.xmm[y as int];
    crate::sound_bytes::lemma_wmod_pow(w);
    lemma_p2(n);
    lemma_pow256_pos(n);
    assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
    crate::sound_bytes::lemma_xmm_lanes(ym, s1.xmm[y as int], s2.xmm[y as int], w);
    lemma_low16_val(n);
    let v = num((ym & low16(n)) as u8, full_w(w));
    if n == 4 {
        assert(((ym & 0x000fu16) as u8) == ((ym as u8) & 0x0fu8)) by (bit_vector);
    } else {
        assert(((ym & 0x00ffu16) as u8) == ((ym as u8) & 0xffu8)) by (bit_vector);
    }
    assert(v.sec == (ym as u8) & wmask(w));
    let (x1, x2) = ((s1.xmm[y as int] as nat % pow2(8 * n)) as u64, (s2.xmm[y as int] as nat % pow2(8 * n)) as u64);
    assert(wmod(w) == pow2(8 * n));
    vstd::arithmetic::div_mod::lemma_mod_bound(s1.xmm[y as int] as int, pow2(8 * n) as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(s2.xmm[y as int] as int, pow2(8 * n) as int);
    assert(val_ok(f, v, x1) && val_ok(f, v, x2));
    assert(lanes_eq(v.sec, x1, x2));
    crate::sound_wr::lemma_wr1(e, f, a, s1, dst, w, v, x1, nx);
    crate::sound_wr::lemma_wr1(e, f, a, s2, dst, w, v, x2, nx);
    crate::sound_wr::lemma_wr2(e, f, a, s1, s2, dst, w, v, x1, x2, nx);
}

/// A store of `n <= 16` bytes of an XMM register's low lanes, in two related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_store_pair(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, m: Mem, n: nat, mk: u16, v1: nat, v2: nat)
    requires pr(e, f, a, s1, s2, nx), 1 <= n <= 16, acc(e, a, m, nx, n, true) is Some,
        forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < n && !bit16(mk, j) ==> byte_of(v1 as int, j) == byte_of(v2 as int, j),
    ensures ({
        let (r, rg) = acc(e, a, m, nx, n, true)->Some_0;
        let x = ea(s1, m, wrap(f.b + nx));
        let a2 = crate::judge_mem::store(a, r, rg, n, |j: int| bit16(mk, j), top8(), false);
        &&& ea(s2, m, wrap(f.b + nx)) == x && writable(s1, x, n) && writable(s2, x, n)
        &&& desc(e, f, a2, crate::sound_wr::put_st(s1, x, n, v1)) && desc(e, f, a2, crate::sound_wr::put_st(s2, x, n, v2))
        &&& agree(e, f, a2, crate::sound_wr::put_st(s1, x, n, v1), crate::sound_wr::put_st(s2, x, n, v2))
    }),
{
    lemma_xstore1(e, f, a, s1, m, nx, n, mk, v1);
    lemma_xstore1(e, f, a, s2, m, nx, n, mk, v2);
    lemma_xstore2(e, f, a, s1, s2, m, nx, n, mk, v1, v2);
}

/// MOVAPS/MOVDQA/MOVUPS/MOVDQU/MOVUPD.
#[verifier::spinoff_prover]
pub proof fn lemma_op_mov128(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, op: Sse, ps: PsKind,
    dst: Opnd, src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx),
        op is Movaps || op is Movdqa || op is Movups || op is Movdqu || op is Movupd,
        post_sse(e, a, op, ps, dst, src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, op, ps, dst, src, imm, nx)->Some_0, s1, s2, Instr::Sse { op, ps, dst, src, imm }, ctx),
{
    reveal(post_sse);
    let al = op is Movaps || op is Movdqa;
    match (dst, src) {
        (Opnd::Xmm(x), _) => {
            lemma_src_pair(e, f, a, s1, s2, nx, src, al);
            let m = src16(e, a, src, al, nx)->Some_0;
            let (v1, v2) = (sse_src(s1, src, al)->Some_0.0, sse_src(s2, src, al)->Some_0.0);
            lemma_xmm_desc(e, f, a, s1, x, m, v1);
            lemma_xmm_desc(e, f, a, s2, x, m, v2);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, v1, v2);
        },
        (Opnd::Mem(mm), Opnd::Xmm(y)) => {
            let (r, rg) = acc(e, a, mm, nx, 16, true)->Some_0;
            let ym = a.xmm[y as int];
            assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
            lemma_store_pair(e, f, a, s1, s2, nx, mm, 16, ym, s1.xmm[y as int] as nat, s2.xmm[y as int] as nat);
            if al {
                lemma_acc_aligned(e, f, a, s1, mm, nx, 16, true);
            }
        },
        _ => { assert(false); },
    }
}

/// The low 8 bytes replaced.
pub proof fn lemma_msd_mask(ma: u16, mb: u16, j: int)
    requires 0 <= j < 16,
    ensures bit16((ma & 0xff00u16) | (mb & 0x00ffu16), j) == if j < 8 { bit16(mb, j) } else { bit16(ma, j) },
{
    let k = j as u16;
    assert(k < 16 ==> (((((ma & 0xff00u16) | (mb & 0x00ffu16)) >> k) & 1u16 == 1u16)
        == (if k < 8 { (mb >> k) & 1u16 == 1u16 } else { (ma >> k) & 1u16 == 1u16 }))) by (bit_vector);
}

/// MOVSD.
#[verifier::spinoff_prover]
pub proof fn lemma_op_movsd(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, ps: PsKind, dst: Opnd,
    src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, Sse::Movsd, ps, dst, src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, Sse::Movsd, ps, dst, src, imm, nx)->Some_0, s1, s2,
        Instr::Sse { op: Sse::Movsd, ps, dst, src, imm }, ctx),
{
    reveal(post_sse);
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Xmm(y)) => {
            let (xm, ym) = (a.xmm[x as int], a.xmm[y as int]);
            assert(lanes16_eq(xm, s1.xmm[x as int], s2.xmm[x as int]));
            assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
            lemma_p2(8);
            lemma_pow256_pos(8);
            let m = (xm & 0xff00u16) | (ym & 0x00ffu16);
            let (d1, d2) = (s1.xmm[x as int], s2.xmm[x as int]);
            let (l1, l2) = (s1.xmm[y as int] as nat % pow2(8 * 8), s2.xmm[y as int] as nat % pow2(8 * 8));
            let (v1, v2) = ((d1 as nat - d1 as nat % pow2(64) + l1) as u128, (d2 as nat - d2 as nat % pow2(64) + l2) as u128);
            assert(8 * 8 == 64);
            vstd::arithmetic::div_mod::lemma_mod_bound(s1.xmm[y as int] as int, pow256(8));
            vstd::arithmetic::div_mod::lemma_mod_bound(s2.xmm[y as int] as int, pow256(8));
            assert forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < 16 && !bit16(m, j)
                implies byte_of(v1 as int, j) == byte_of(v2 as int, j) by {
                lemma_msd_mask(xm, ym, j);
                lemma_merge128(d1, l1, j);
                lemma_merge128(d2, l2, j);
                if j < 8 {
                    lemma_byte_trunc(s1.xmm[y as int] as int, 8, j);
                    lemma_byte_trunc(s2.xmm[y as int] as int, 8, j);
                }
            }
            lemma_xmm_desc(e, f, a, s1, x, m, v1);
            lemma_xmm_desc(e, f, a, s2, x, m, v2);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, v1, v2);
        },
        (Opnd::Xmm(x), Opnd::Mem(mm)) => {
            let (r, rg) = acc(e, a, mm, nx, 8, false)->Some_0;
            lemma_load_lanes(e, f, a, s1, s2, mm, nx, 8);
            let xa = ea(s1, mm, wrap(f.b + nx));
            let m = mem16(a, r, rg, 8);
            let (v1, v2) = (le_bytes(s1.mem, xa, 8) as u128, le_bytes(s2.mem, xa, 8) as u128);
            lemma_xmm_desc(e, f, a, s1, x, m, v1);
            lemma_xmm_desc(e, f, a, s2, x, m, v2);
            lemma_xmm_agree(e, f, a, s1, s2, x, m, v1, v2);
        },
        (Opnd::Mem(mm), Opnd::Xmm(y)) => {
            let ym = a.xmm[y as int];
            assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
            lemma_p2(8);
            lemma_pow256_pos(8);
            let (v1, v2) = (s1.xmm[y as int] as nat % pow2(8 * 8), s2.xmm[y as int] as nat % pow2(8 * 8));
            assert forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < 8 && !bit16(ym, j)
                implies byte_of(v1 as int, j) == byte_of(v2 as int, j) by {
                lemma_byte_trunc(s1.xmm[y as int] as int, 8, j);
                lemma_byte_trunc(s2.xmm[y as int] as int, 8, j);
            }
            lemma_store_pair(e, f, a, s1, s2, nx, mm, 8, ym, v1, v2);
        },
        _ => { assert(false); },
    }
}

/// PINSRW's merged mask and values in two related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_pinsrw_pair(dm: u16, d1: u128, d2: u128, k: int, v1: nat, v2: nat, l: u16)
    requires lanes16_eq(dm, d1, d2), 0 <= k < 8, v1 < 65536, v2 < 65536,
        forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < 2 && !bit16(l, j) ==> byte_of(v1 as int, j) == byte_of(v2 as int, j),
    ensures lanes16_eq(
        mk16(|j: int| if j == 2 * k || j == 2 * k + 1 { bit16(l, j - 2 * k) } else { bit16(dm, j) }),
        ins_val(d1, k as nat, v1), ins_val(d2, k as nat, v2)),
{
    let g = |j: int| if j == 2 * k || j == 2 * k + 1 { bit16(l, j - 2 * k) } else { bit16(dm, j) };
    assert forall|j: int| #![trigger byte_of(ins_val(d1, k as nat, v1) as int, j)] 0 <= j < 16 && !bit16(mk16(g), j)
        implies byte_of(ins_val(d1, k as nat, v1) as int, j) == byte_of(ins_val(d2, k as nat, v2) as int, j) by {
        lemma_bit16_mk16(g, j);
        lemma_pinsrw_byte(d1, k as nat, v1, j);
        lemma_pinsrw_byte(d2, k as nat, v2, j);
    }
}

/// `bit16 (sec & 3)` is the byte-secrecy bit for the two low lanes.
pub proof fn lemma_bit_and3(sec: u8, j: int)
    requires 0 <= j < 2,
    ensures bit16((sec as u16) & 3u16, j) == crate::taint_ops::bit8(sec, j),
{
    let k = j as u16;
    assert(k < 2 ==> ((((sec as u16) & 3u16) >> k) & 1u16 == 1u16) == (((sec >> (k as u8)) & 1u8) == 1u8)) by (bit_vector);
}

/// PINSRW.
#[verifier::spinoff_prover]
pub proof fn lemma_op_pinsrw(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, ps: PsKind, x: u8,
    src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, Sse::Pinsrw, ps, Opnd::Xmm(x), src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, Sse::Pinsrw, ps, Opnd::Xmm(x), src, imm, nx)->Some_0, s1, s2,
        Instr::Sse { op: Sse::Pinsrw, ps, dst: Opnd::Xmm(x), src, imm }, ctx),
{
    reveal(post_sse);
    assert(x < 16);
    let k = (imm % 8) as int;
    let dm = a.xmm[x as int];
    assert(lanes16_eq(dm, s1.xmm[x as int], s2.xmm[x as int]));
    let (d1, d2) = (s1.xmm[x as int], s2.xmm[x as int]);
    match src {
        Opnd::Reg(r) => {
            crate::seed_wit::lemma_gpr_of(r);
            let i = gpr_index(r) as int;
            let sec = gpr(a, r).sec;
            assert(lanes_eq(sec, s1.gpr[i], s2.gpr[i]));
            let (v1, v2) = (s1.gpr[i] as nat % 0x1_0000, s2.gpr[i] as nat % 0x1_0000);
            lemma_p2(2);
            assert(pow256(2) == 65536) by { reveal_with_fuel(pow256, 3); }
            vstd::arithmetic::div_mod::lemma_mod_bound(s1.gpr[i] as int, 65536);
            vstd::arithmetic::div_mod::lemma_mod_bound(s2.gpr[i] as int, 65536);
            let l = (sec as u16) & 3u16;
            assert forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < 2 && !bit16(l, j)
                implies byte_of(v1 as int, j) == byte_of(v2 as int, j) by {
                lemma_bit_and3(sec, j);
                lemma_byte_trunc(s1.gpr[i] as int, 2, j);
                lemma_byte_trunc(s2.gpr[i] as int, 2, j);
            }
            lemma_pinsrw_pair(dm, d1, d2, k, v1, v2, l);
            let m = mk16(|j: int| if j == 2 * k || j == 2 * k + 1 { bit16(l, j - 2 * k) } else { bit16(dm, j) });
            lemma_xmm_desc(e, f, a, s1, x, m, ins_val(d1, k as nat, v1));
            lemma_xmm_desc(e, f, a, s2, x, m, ins_val(d2, k as nat, v2));
            lemma_xmm_agree(e, f, a, s1, s2, x, m, ins_val(d1, k as nat, v1), ins_val(d2, k as nat, v2));
        },
        Opnd::Mem(mm) => {
            let (r, rg) = acc(e, a, mm, nx, 2, false)->Some_0;
            lemma_load_lanes(e, f, a, s1, s2, mm, nx, 2);
            let xa = ea(s1, mm, wrap(f.b + nx));
            let l = mem16(a, r, rg, 2);
            let (v1, v2) = (le_bytes(s1.mem, xa, 2), le_bytes(s2.mem, xa, 2));
            assert(pow256(2) == 65536) by { reveal_with_fuel(pow256, 3); }
            crate::sound_bytes::lemma_le_bytes(s1.mem, xa, 2, 0);
            crate::sound_bytes::lemma_le_bytes(s2.mem, xa, 2, 0);
            lemma_pinsrw_pair(dm, d1, d2, k, v1, v2, l);
            let m = mk16(|j: int| if j == 2 * k || j == 2 * k + 1 { bit16(l, j - 2 * k) } else { bit16(dm, j) });
            lemma_xmm_desc(e, f, a, s1, x, m, ins_val(d1, k as nat, v1));
            lemma_xmm_desc(e, f, a, s2, x, m, ins_val(d2, k as nat, v2));
            lemma_xmm_agree(e, f, a, s1, s2, x, m, ins_val(d1, k as nat, v1), ins_val(d2, k as nat, v2));
        },
        _ => { assert(false); },
    }
}

/// PMOVMSKB.
#[verifier::spinoff_prover]
pub proof fn lemma_op_pmovmskb(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, ps: PsKind,
    dst: Opnd, y: u8, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, Sse::Pmovmskb, ps, dst, Opnd::Xmm(y), imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, Sse::Pmovmskb, ps, dst, Opnd::Xmm(y), imm, nx)->Some_0, s1, s2,
        Instr::Sse { op: Sse::Pmovmskb, ps, dst, src: Opnd::Xmm(y), imm }, ctx),
{
    reveal(post_sse);
    assert(y < 16);
    let ym = a.xmm[y as int];
    assert(lanes16_eq(ym, s1.xmm[y as int], s2.xmm[y as int]));
    lemma_movmsk(ym, s1.xmm[y as int], s2.xmm[y as int]);
    let (x1, x2) = (msk_val(s1.xmm[y as int]) as u64, msk_val(s2.xmm[y as int]) as u64);
    let v = num(msk_sec(ym), num_w(Width::W4, 0, 0xffff, None));
    assert(val_ok(f, v, x1) && val_ok(f, v, x2));
    crate::sound_wr::lemma_wr1(e, f, a, s1, dst, Width::W4, v, x1, nx);
    crate::sound_wr::lemma_wr1(e, f, a, s2, dst, Width::W4, v, x2, nx);
    crate::sound_wr::lemma_wr2(e, f, a, s1, s2, dst, Width::W4, v, x1, x2, nx);
}

/// Every SSE instruction `post_sse` accepts, in a pair of related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_op_all(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, op: Sse, ps: PsKind,
    dst: Opnd, src: Opnd, imm: u8)
    requires pr(e, f, a, s1, s2, nx), post_sse(e, a, op, ps, dst, src, imm, nx) is Some,
    ensures rr(e, f, post_sse(e, a, op, ps, dst, src, imm, nx)->Some_0, s1, s2, Instr::Sse { op, ps, dst, src, imm }, ctx),
{
    if op is Movd || op is Movq {
        if let Opnd::Xmm(x) = dst {
            lemma_op_movgx_in(e, f, a, s1, s2, nx, ctx, op, ps, x, src, imm);
        } else {
            reveal(post_sse);
            if let Opnd::Xmm(y) = src {
                lemma_op_movgx_out(e, f, a, s1, s2, nx, ctx, op, ps, dst, y, imm);
            } else { assert(false); }
        }
    } else if op is Movaps || op is Movdqa || op is Movups || op is Movdqu || op is Movupd {
        lemma_op_mov128(e, f, a, s1, s2, nx, ctx, op, ps, dst, src, imm);
    } else if op is Movsd {
        lemma_op_movsd(e, f, a, s1, s2, nx, ctx, ps, dst, src, imm);
    } else if op is Pinsrw {
        reveal(post_sse);
        if let Opnd::Xmm(x) = dst { lemma_op_pinsrw(e, f, a, s1, s2, nx, ctx, ps, x, src, imm); } else { assert(false); }
    } else if op is Pmovmskb {
        reveal(post_sse);
        if let Opnd::Xmm(y) = src { lemma_op_pmovmskb(e, f, a, s1, s2, nx, ctx, ps, dst, y, imm); } else { assert(false); }
    } else if op is PsImm {
        lemma_op_psimm(e, f, a, s1, s2, nx, ctx, ps, dst, src, imm);
    } else {
        lemma_op_gen(e, f, a, s1, s2, nx, ctx, op, ps, dst, src, imm);
    }
}

/// Public 16 lanes: equal registers.
pub proof fn lemma_xmm_pub_eq(x1: u128, x2: u128)
    requires lanes16_eq(0u16, x1, x2),
    ensures x1 == x2,
{
    assert forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 16 implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        let k = j as u16;
        assert(k < 16 ==> ((0u16 >> k) & 1u16) != 1u16) by (bit_vector);
    }
    crate::sound_bytes::lemma_low_eq(x1 as int, x2 as int, 16);
    lemma_pow256_16();
    vstd::arithmetic::div_mod::lemma_small_mod(x1 as nat, pow256(16) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(x2 as nat, pow256(16) as nat);
}

/// A public data operand reads, in two related runs, equal values (`Vt`'s payload).
#[verifier::spinoff_prover]
pub proof fn lemma_xv_pair(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, o: Opnd)
    requires pr0(e, f, a, s1, s2, nx), crate::judge_post::xop_pub(e, a, o, nx),
    ensures crate::sem_data::xv(s1, o) == crate::sem_data::xv(s2, o),
{
    match o {
        Opnd::Xmm(y) => {
            assert(lanes16_eq(a.xmm[y as int], s1.xmm[y as int], s2.xmm[y as int]));
            lemma_xmm_pub_eq(s1.xmm[y as int], s2.xmm[y as int]);
        },
        Opnd::Reg(r) => {
            crate::seed_wit::lemma_gpr_of(r);
            let i = gpr_index(r) as int;
            assert(lanes_eq(a.gpr[i].sec, s1.gpr[i], s2.gpr[i]));
            lemma_lanes_all(s1.gpr[i], s2.gpr[i]);
        },
        Opnd::Imm(_) | Opnd::RegH(_) => {},
        Opnd::Mem(mm) => {
            let (r, rg) = acc(e, a, mm, nx, 8, false)->Some_0;
            lemma_load_lanes(e, f, a, s1, s2, mm, nx, 8);
            let xa = ea(s1, mm, wrap(f.b + nx));
            crate::sound_bytes::lemma_le_bytes(s1.mem, xa, 8, 0);
            crate::sound_bytes::lemma_le_bytes(s2.mem, xa, 8, 0);
            crate::sound_bytes::lemma_pow256_8();
            let (v1, v2) = (le_bytes(s1.mem, xa, 8) as u64, le_bytes(s2.mem, xa, 8) as u64);
            assert forall|j: int| #![trigger byte_of(v1 as int, j)] 0 <= j < 8 implies byte_of(v1 as int, j) == byte_of(v2 as int, j) by {
                lemma_bit16_mk16(|j: int| j < 8 && crate::judge_mem::mem_sec(a, r, rg, j), j);
            }
            crate::sound_bytes::lemma_bytes_eq(v1, v2);
        },
    }
}

} // verus!
