//! `rep movs` / `rep stos` (B3e): for a pair of runs related at `a`, `sem_str::exec_str` of each does not fault, leaves a
//! state `judge_sse::post_rep` describes, and the two runs leak the same events and stay related.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, loaded};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, set_gpr, span_ok, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{imax0, post_rep, rep_adv, rep_elt, rep_reg, rep_rel, rep_span};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, read64, wrap, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_str::exec_str;
#[cfg(verus_keep_ghost)]
use crate::sound_sse_op::{pr, r1, r2};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{le_bytes, mapped, put_bytes, wmod, writable, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sem_str::{copy_fwd, fill_fwd};
#[cfg(verus_keep_ghost)]
use crate::sound_sse_cp::*;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::*;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
#[cfg(verus_keep_ghost)]
use crate::sound_val::lemma_wrap_add;
#[cfg(verus_keep_ghost)]
use crate::sound_wr::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// A claim the two runs agree on at the address `y`, or an image byte.
pub open spec fn qpub(e: Env, f: Frame, a: AbsSt, y: u64) -> bool {
    (exists|r2: Region, q: int| #[trigger] pub_at(a, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y)
        || in_image(e.img, f.b, y)
}

/// Agreeing runs are equal on `qpub`.
pub proof fn lemma_qpub_eq(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2),
    ensures forall|y: u64| #[trigger] qpub(e, f, a, y) ==> s1.mem[y] == s2.mem[y],
{
    assert forall|y: u64| #[trigger] qpub(e, f, a, y) implies s1.mem[y] == s2.mem[y] by {
        if exists|r2: Region, q: int| #[trigger] pub_at(a, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y {
            let (r2, q) = choose|r2: Region, q: int| #[trigger] pub_at(a, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y;
        }
    }
}

/// What cutting `[l, h)` out of a region's claims leaves public: an old claim outside the cut.
pub proof fn lemma_cut_pub(a: AbsSt, r: Region, l: i128, h: i128, r2: Region, q: int)
    requires pub_at(AbsSt { mem: cut_region(a.mem, r, l, h), ..a }, r2, q),
    ensures pub_at(a, r2, q), r2 == r ==> (q < l || q >= h),
{
    let a2 = AbsSt { mem: cut_region(a.mem, r, l, h), ..a };
    let (i, j) = choose|i: int, j: int| #![trigger a2.mem[i].ivs[j]] 0 <= i < a2.mem.len() && a2.mem[i].region == r2
        && 0 <= j < a2.mem[i].ivs.len() && !a2.mem[i].ivs[j].2 && a2.mem[i].ivs[j].0 <= q < a2.mem[i].ivs[j].1;
    let t = a.mem[i];
    if t.region == r {
        let jj = j / 2;
        assert(a.mem[i].ivs[jj].0 <= q < a.mem[i].ivs[jj].1 && !a.mem[i].ivs[jj].2 && (q < l || q >= h));
        assert(pub_at(a, r2, q)) by { assert(a.mem[i].ivs[jj] == a.mem[i].ivs[jj]); }
    } else {
        assert(pub_at(a, r2, q)) by { assert(a.mem[i].ivs[j] == a.mem[i].ivs[j]); }
    }
}

/// A memory `m2` that differs from `s.mem` only inside a mapped, writable span keeps the frame and every stack slot
/// outside the span.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_mem(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat, m2: Map<u64, u8>)
    requires frame_ok(e, f, s), wreg(e, r), span_at(e, f, r, o, x, n), n > 0, mapped(s, x, n), m2.dom() == s.mem.dom(),
        forall|y: u64| !(x <= y < x + n) ==> #[trigger] m2[y] == s.mem[y],
    ensures ({
        let t = MState { mem: m2, ..s };
        &&& frame_ok(e, f, t)
        &&& forall|p: int| in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) && !(r is Stack && o < p + 8 && p < o + n)
            ==> #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p))
    }),
{
    let v = le_bytes(m2, x, n);
    let t = MState { mem: m2, ..s };
    let u = put_st(s, x, n, v);
    lemma_put_st(s, x, n, v);
    assert forall|y: u64| #[trigger] u.mem[y] == m2[y] by {
        if x <= y < x + n {
            lemma_le_bytes(m2, x, n, y - x);
        }
    }
    assert(u.mem =~= m2);
    assert(u == t);
    lemma_frame_put(e, f, s, r, o, x, n, v);
    assert forall|p: int| in_reg(e, f, Region::Stack, p) && in_reg(e, f, Region::Stack, p + 7) && !(r is Stack && o < p + 8 && p < o + n)
        implies #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)) by {
        lemma_slot_kept(e, f, s, r, o, x, n, v, p);
    }
}

/// A `rep` pointer's offset, and its span over `k` elements: inside the region, and writable if `wr`.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_span(e: Env, f: Frame, s: MState, p: AbsVal, c: AbsVal, eb: nat, wr: bool, x: u64, k: nat) -> (o: int)
    requires frame_ok(e, f, s), 1 <= eb, rep_span(e, p, c, eb as int, wr) is Some, val_ok(f, p, x), c.kind is Num,
        k <= c.range.hi, lt_ok(f, c.range.lt, k as int),
    ensures ({
        let r = rep_span(e, p, c, eb as int, wr)->Some_0;
        &&& ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && o + k * eb <= p.range.hi + c.range.hi * eb
        &&& (k > 0 ==> span_at(e, f, r, o, x, (k * eb) as nat))
        &&& (wr ==> wreg(e, r))
    }),
{
    let r = rep_span(e, p, c, eb as int, wr)->Some_0;
    let ehi = p.range.hi + c.range.hi * eb;
    let elt = rep_elt(p, c, eb as int);
    assert(p.kind == Kind::Ptr(r));
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
    assert(k * eb <= c.range.hi * eb) by (nonlinear_arith) requires k <= c.range.hi, 1 <= eb;
    assert(0 <= k * eb) by (nonlinear_arith) requires 1 <= eb;
    assert(span_ok(e, r, p.range.lo as int, ehi, elt, wr));
    if k > 0 {
        assert(0 < k * eb) by (nonlinear_arith) requires 0 < k, 1 <= eb;
        let n = (k * eb) as nat;
        match r {
            Region::Stack => lemma_span_stack(e, f, s, p.range.lo as int, ehi, o, x, n),
            Region::View(kk) => {
                if e.seed.views@[kk as int].len matches ViewLen::Fixed(nn) && ehi <= nn as int {
                    assert(o + n <= f.views[kk as int].1);
                } else {
                    let vl = f.views[kk as int].1;
                    if p.range.lt is Some {
                        assert(o + n <= vl);
                    } else {
                        assert(eb == 1);
                        assert(o + n <= vl);
                    }
                }
                lemma_span_view(e, f, s, kk, o, x, n);
            },
            Region::Image => {
                let sg = choose|sg: int| #![trigger e.img.segs@[sg]] 0 <= sg < e.img.segs@.len()
                    && e.img.segs@[sg].vaddr as int <= p.range.lo as int && ehi <= e.img.segs@[sg].vaddr as int + e.img.segs@[sg].memsz as int;
                lemma_span_image(e, f, s, sg, o, x, n);
            },
            Region::Len(_) => {},
        }
    }
    o
}

/// A `rep` pointer's region, offset and span over `k` elements (`rep_reg`): by its window (`lemma_rep_span`) or by the
/// facts (`sound_rel_acc::lemma_rep_rel`).
#[verifier::spinoff_prover]
pub proof fn lemma_rep_reg(e: Env, f: Frame, a: AbsSt, s: MState, pr: Gpr, eb: nat, wr: bool, x: u64, k: nat) -> (o: int)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), 1 <= eb <= 8, rep_reg(e, a, pr, eb as int, wr) is Some, pr == Gpr::Rdi || pr == Gpr::Rsi,
        x == s.gpr[gpr_index(pr) as int], k == s.gpr[1], gpr(a, Gpr::Rcx).kind is Num, gpr(a, Gpr::Rcx).range.hi >= 0,
        gpr(a, Gpr::Rcx).range.lo >= 0,
    ensures ({
        let (r, h) = rep_reg(e, a, pr, eb as int, wr)->Some_0;
        let p = gpr(a, pr);
        let c = gpr(a, Gpr::Rcx);
        &&& p.kind == Kind::Ptr(r) && ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi
        &&& o + k * eb <= p.range.hi + c.range.hi * eb && p.range.hi + c.range.hi * eb <= i128_max()
        &&& o + k * eb <= h && h <= i128_max() && c.range.lo <= k <= c.range.hi
        &&& (k > 0 ==> span_at(e, f, r, o, x, (k * eb) as nat))
        &&& (wr ==> wreg(e, r))
    }),
{
    let p = gpr(a, pr);
    let c = gpr(a, Gpr::Rcx);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rsi) == 6 && gpr_index(Gpr::Rdi) == 7);
    assert(val_ok(f, a.gpr[1], s.gpr[1]) && val_ok(f, a.gpr[gpr_index(pr) as int], s.gpr[gpr_index(pr) as int]));
    crate::sound_val::lemma_win_unsigned(f, c, s.gpr[1]);
    if rep_span(e, p, c, eb as int, wr) is Some {
        assert(rep_span(e, p, c, eb as int, wr) == Some(p.kind->Ptr_0));
        assert(span_ok(e, p.kind->Ptr_0, p.range.lo as int, p.range.hi + c.range.hi * eb, rep_elt(p, c, eb as int), wr));
        lemma_rep_span(e, f, s, p, c, eb, wr, x, k)
    } else {
        let o = crate::sound_rel_acc::lemma_rep_rel(e, f, a, s, pr, eb, wr, x, k);
        assert(o + k * eb <= p.range.hi + c.range.hi * eb) by (nonlinear_arith)
            requires o <= p.range.hi, k <= c.range.hi, 1 <= eb;
        o
    }
}

/// What the memory and abstract state after a `rep` have in common with the one before.
pub open spec fn rep_hyp(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, a1: AbsSt, m1: Map<u64, u8>, m2: Map<u64, u8>,
    r: Region, o1: int, o2: int, x: u64, n: nat, lo: i128, h: int, p: bool) -> bool {
    &&& desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) && a.cmp is None
    &&& a1.gpr.len() == 16 && a1.flags == a.flags && a1.xmm == a.xmm && a1.cmp == a.cmp
    &&& a1.mem == (if p { a.mem } else { cut_region(a.mem, r, lo, h as i128) })
    &&& a1.stk == (if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk })
    &&& h <= i128_max()
    &&& m1.dom() == s1.mem.dom() && m2.dom() == s2.mem.dom()
    &&& forall|y: u64| !(x <= y < x + n) ==> #[trigger] m1[y] == s1.mem[y]
    &&& forall|y: u64| !(x <= y < x + n) ==> #[trigger] m2[y] == s2.mem[y]
    &&& n > 0 ==> wreg(e, r) && span_at(e, f, r, o1, x, n) && span_at(e, f, r, o2, x, n) && mapped(s1, x, n) && mapped(s2, x, n)
        && lo <= o1 && o1 + n <= h && lo <= o2 && o2 + n <= h
    &&& p ==> forall|y: u64| (qpub(e, f, a, y) || (x <= y < x + n)) ==> #[trigger] m1[y] == m2[y]
}

/// The state after: registers `g`, memory `m`.
pub open spec fn rep_t(s: MState, g: Seq<u64>, m: Map<u64, u8>) -> MState { MState { gpr: g, mem: m, ..s } }

/// A retained stack slot: from the old slots, outside the written span.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_slot(a: AbsSt, a1: AbsSt, r: Region, lo: i128, h: int, k: int) -> (k0: int)
    requires a1.stk == (if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk }),
        0 <= k < a1.stk.len(),
    ensures 0 <= k0 < a.stk.len(), a.stk[k0] == a1.stk[k], r is Stack ==> !(a.stk[k0].0 < h && lo < a.stk[k0].0 + 8),
{
    broadcast use vstd::seq_lib::group_filter_ensures;
    if r is Stack {
        let pred = |s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8);
        assert(a.stk.filter(pred).contains(a1.stk[k]));
        a.stk.lemma_filter_contains_rev(pred, a1.stk[k]);
        choose|k0: int| 0 <= k0 < a.stk.len() && a.stk[k0] == a1.stk[k]
    } else {
        k
    }
}

/// The retained slot's bytes are as they were.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_kept(e: Env, f: Frame, s: MState, m: Map<u64, u8>, r: Region, o: int, x: u64, n: nat, lo: i128, h: int,
    sl: (i128, AbsVal))
    requires frame_ok(e, f, s), m.dom() == s.mem.dom(), forall|y: u64| !(x <= y < x + n) ==> #[trigger] m[y] == s.mem[y],
        n > 0 ==> wreg(e, r) && span_at(e, f, r, o, x, n) && mapped(s, x, n) && lo <= o && o + n <= h,
        r is Stack ==> !(sl.0 < h && lo < sl.0 + 8),
        in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7),
    ensures read64(MState { mem: m, ..s }, addr(f, Region::Stack, sl.0 as int)) == read64(s, addr(f, Region::Stack, sl.0 as int)),
{
    if n == 0 {
        assert(m =~= s.mem);
        assert(MState { mem: m, ..s } == s);
    } else {
        lemma_rep_mem(e, f, s, r, o, x, n, m);
    }
}

/// The state after a `rep` is described by `a1`.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_desc(e: Env, f: Frame, a: AbsSt, s: MState, a1: AbsSt, g: Seq<u64>, m: Map<u64, u8>,
    r: Region, o: int, x: u64, n: nat, lo: i128, h: int)
    requires desc(e, f, a, s), a.cmp is None, a1.gpr.len() == 16, a1.flags == a.flags, a1.xmm == a.xmm, a1.cmp == a.cmp,
        a1.lens == a.lens, a1.stk == (if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk }),
        g.len() == 16, forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a1.gpr[k], g[k]),
        m.dom() == s.mem.dom(), forall|y: u64| !(x <= y < x + n) ==> #[trigger] m[y] == s.mem[y],
        n > 0 ==> wreg(e, r) && span_at(e, f, r, o, x, n) && mapped(s, x, n) && lo <= o && o + n <= h,
    ensures desc(e, f, a1, rep_t(s, g, m)),
{
    let t = rep_t(s, g, m);
    let tm = MState { mem: m, ..s };
    if n == 0 {
        assert(m =~= s.mem);
        assert(tm == s);
    } else {
        lemma_rep_mem(e, f, s, r, o, x, n, m);
    }
    assert(frame_ok(e, f, tm));
    assert(frame_ok(e, f, t));
    assert forall|k: int| 0 <= k < a1.stk.len() implies slot_ok(e, f, #[trigger] a1.stk[k], t) by {
        let k0 = lemma_rep_slot(a, a1, r, lo, h, k);
        let sl = a1.stk[k];
        assert(slot_ok(e, f, a.stk[k0], s));
        if in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7) {
            lemma_rep_kept(e, f, s, m, r, o, x, n, lo, h, sl);
            assert(read64(t, addr(f, Region::Stack, sl.0 as int)) == read64(s, addr(f, Region::Stack, sl.0 as int)));
        }
    }
    assert(desc(e, f, a1, t));
}

/// A byte outside the written span, outside the cut, or an image byte, the two runs agree on after.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_outside(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, a1: AbsSt, m1: Map<u64, u8>, m2: Map<u64, u8>,
    r: Region, o1: int, o2: int, x: u64, n: nat, lo: i128, h: int, p: bool, y: u64)
    requires rep_hyp(e, f, a, s1, s2, a1, m1, m2, r, o1, o2, x, n, lo, h, p),
        (exists|r2: Region, q: int| #[trigger] pub_at(a1, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y) || in_image(e.img, f.b, y),
    ensures m1[y] == m2[y],
{
    if n == 0 {
        assert(!(x <= y < x + n));
        assert(s1.mem[y] == s2.mem[y]) by {
            if in_image(e.img, f.b, y) {
            } else {
                let (r2, q) = choose|r2: Region, q: int| #[trigger] pub_at(a1, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y;
                if p {
                    assert(pub_at(a, r2, q));
                } else {
                    lemma_cut_pub(a, r, lo, h as i128, r2, q);
                    assert(pub_at(a, r2, q));
                }
            }
        }
    } else if p {
        if in_image(e.img, f.b, y) {
        } else {
            let (r2, q) = choose|r2: Region, q: int| #[trigger] pub_at(a1, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y;
            assert(pub_at(a, r2, q));
            assert(qpub(e, f, a, y));
        }
    } else if in_image(e.img, f.b, y) {
        lemma_unwritten_img(e, f, s1, r, o1, x, n, y);
        lemma_unwritten_img(e, f, s2, r, o2, x, n, y);
    } else {
        let (r2, q) = choose|r2: Region, q: int| #[trigger] pub_at(a1, r2, q) && in_reg(e, f, r2, q) && addr(f, r2, q) == y;
        lemma_cut_pub(a, r, lo, h as i128, r2, q);
        lemma_unwritten(e, f, s1, r, o1, x, n, r2, q);
        lemma_unwritten(e, f, s2, r, o2, x, n, r2, q);
    }
}

/// The two states after a `rep` agree at `a1`.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_agree(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, a1: AbsSt, g1: Seq<u64>, g2: Seq<u64>,
    m1: Map<u64, u8>, m2: Map<u64, u8>, r: Region, o1: int, o2: int, x: u64, n: nat, lo: i128, h: int, p: bool)
    requires rep_hyp(e, f, a, s1, s2, a1, m1, m2, r, o1, o2, x, n, lo, h, p), g1.len() == 16, g2.len() == 16,
        forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] a1.gpr[k]).sec, g1[k], g2[k]),
    ensures agree(e, f, a1, rep_t(s1, g1, m1), rep_t(s2, g2, m2)),
{
    let (t1, t2) = (rep_t(s1, g1, m1), rep_t(s2, g2, m2));
    assert forall|r2: Region, q: int| #[trigger] pub_at(a1, r2, q) && in_reg(e, f, r2, q)
        implies t1.mem[addr(f, r2, q)] == t2.mem[addr(f, r2, q)] by {
        lemma_rep_outside(e, f, a, s1, s2, a1, m1, m2, r, o1, o2, x, n, lo, h, p, addr(f, r2, q));
    }
    assert forall|y: u64| #[trigger] in_image(e.img, f.b, y) implies t1.mem[y] == t2.mem[y] by {
        lemma_rep_outside(e, f, a, s1, s2, a1, m1, m2, r, o1, o2, x, n, lo, h, p, y);
    }
    assert forall|k: int| 0 <= k < a1.stk.len() implies slot_eq(e, f, #[trigger] a1.stk[k], t1, t2) by {
        let k0 = lemma_rep_slot(a, a1, r, lo, h, k);
        let sl = a1.stk[k];
        assert(slot_eq(e, f, a.stk[k0], s1, s2));
        if in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7) {
            lemma_rep_kept(e, f, s1, m1, r, o1, x, n, lo, h, sl);
            lemma_rep_kept(e, f, s2, m2, r, o2, x, n, lo, h, sl);
        }
    }
}

/// A `rep` pointer advanced by `k` elements is described by `rep_adv`.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_adv_ok(f: Frame, p: AbsVal, c: AbsVal, eb: nat, r: Region, o: int, x: u64, k: nat)
    requires 1 <= eb, p.kind == Kind::Ptr(r), ptr_off(f, r, o, x), p.range.lo <= o <= p.range.hi, c.kind is Num,
        c.range.lo <= k <= c.range.hi, o + k * eb <= p.range.hi + c.range.hi * eb, p.range.hi + c.range.hi * eb <= i128_max(),
    ensures val_ok(f, rep_adv(p, c, eb as int), cwrap(x as int + (k * eb) as int)),
{
    assert(k * eb >= imax0(c.range.lo as int) * eb) by (nonlinear_arith)
        requires k >= imax0(c.range.lo as int), 1 <= eb, imax0(c.range.lo as int) >= 0;
    assert(0 <= k * eb) by (nonlinear_arith) requires 1 <= eb;
    let v = rep_adv(p, c, eb as int);
    let n = (k * eb) as int;
    assert(v.kind == Kind::Ptr(r));
    lemma_wrap_add(base(f, r) + o, n);
    assert(ptr_off(f, r, o + n, cwrap(x as int + n)));
    assert(v.range.lo <= o + n <= v.range.hi);
}

/// A mapped destination: every byte is in the domain.
pub proof fn lemma_mapped_dom(s: MState, x: u64, n: nat)
    requires mapped(s, x, n), x + n <= 0x1_0000_0000_0000_0000int,
    ensures forall|y: u64| x <= y < x + n ==> s.mem.dom().contains(y),
{
    assert forall|y: u64| x <= y < x + n implies s.mem.dom().contains(y) by {
        lemma_wrap_id(y as int);
        assert(cwrap(x + (y - x)) == y);
    }
}

/// What a forward copy does to memory, in two related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_copy_mem(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, xs: u64, xd: u64, k: nat, eb: nat, p: bool)
    requires agree(e, f, a, s1, s2), 1 <= eb, xs + k * eb <= 0x1_0000_0000_0000_0000int, xd + k * eb <= 0x1_0000_0000_0000_0000int,
        mapped(s1, xd, k * eb), mapped(s2, xd, k * eb),
        p ==> forall|y: u64| xs <= y < xs + k * eb ==> #[trigger] qpub(e, f, a, y),
    ensures ({
        let (m1, m2) = (copy_fwd(s1.mem, xs, xd, k, eb), copy_fwd(s2.mem, xs, xd, k, eb));
        &&& m1.dom() == s1.mem.dom() && m2.dom() == s2.mem.dom()
        &&& forall|y: u64| !(xd <= y < xd + k * eb) ==> #[trigger] m1[y] == s1.mem[y]
        &&& forall|y: u64| !(xd <= y < xd + k * eb) ==> #[trigger] m2[y] == s2.mem[y]
        &&& p ==> forall|y: u64| (qpub(e, f, a, y) || (xd <= y < xd + k * eb)) ==> #[trigger] m1[y] == m2[y]
    }),
{
    lemma_mapped_dom(s1, xd, (k * eb) as nat);
    lemma_mapped_dom(s2, xd, (k * eb) as nat);
    lemma_copy_props(s1.mem, xs, xd, k, eb);
    lemma_copy_props(s2.mem, xs, xd, k, eb);
    if p {
        lemma_qpub_eq(e, f, a, s1, s2);
        let q = |y: u64| qpub(e, f, a, y);
        lemma_copy_eq(s1.mem, s2.mem, xs, xd, k, eb, q);
    }
}

/// What a forward fill does to memory, in two related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_fill_mem(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, xd: u64, k: nat, eb: nat, v1: nat, v2: nat, p: bool)
    requires agree(e, f, a, s1, s2), 1 <= eb, xd + k * eb <= 0x1_0000_0000_0000_0000int,
        mapped(s1, xd, k * eb), mapped(s2, xd, k * eb), p ==> v1 == v2,
    ensures ({
        let (m1, m2) = (fill_fwd(s1.mem, xd, k, eb, v1), fill_fwd(s2.mem, xd, k, eb, v2));
        &&& m1.dom() == s1.mem.dom() && m2.dom() == s2.mem.dom()
        &&& forall|y: u64| !(xd <= y < xd + k * eb) ==> #[trigger] m1[y] == s1.mem[y]
        &&& forall|y: u64| !(xd <= y < xd + k * eb) ==> #[trigger] m2[y] == s2.mem[y]
        &&& p ==> forall|y: u64| (qpub(e, f, a, y) || (xd <= y < xd + k * eb)) ==> #[trigger] m1[y] == m2[y]
    }),
{
    lemma_mapped_dom(s1, xd, (k * eb) as nat);
    lemma_mapped_dom(s2, xd, (k * eb) as nat);
    lemma_fill_props(s1.mem, xd, k, eb, v1);
    lemma_fill_props(s2.mem, xd, k, eb, v2);
    if p {
        lemma_qpub_eq(e, f, a, s1, s2);
        let q = |y: u64| qpub(e, f, a, y);
        lemma_fill_eq(s1.mem, s2.mem, xd, k, eb, v1, q);
    }
}

/// Every register of the state after a `rep` is described.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_regs(f: Frame, a: AbsSt, a1: AbsSt, s: MState, movs: bool, rd: Region, od: int, rs: Region, os: int,
    eb: nat, k: nat)
    requires a.gpr.len() == 16, s.gpr.len() == 16, forall|j: int| 0 <= j < 16 ==> val_ok(f, #[trigger] a.gpr[j], s.gpr[j]),
        1 <= eb, a.gpr[1].kind is Num, s.gpr[1] == k, a.gpr[1].range.lo <= k <= a.gpr[1].range.hi,
        a.gpr[7].kind == Kind::Ptr(rd), ptr_off(f, rd, od, s.gpr[7]), a.gpr[7].range.lo <= od <= a.gpr[7].range.hi,
        od + k * eb <= a.gpr[7].range.hi + a.gpr[1].range.hi * eb,
        a.gpr[7].range.hi + a.gpr[1].range.hi * eb <= i128_max(),
        movs ==> a.gpr[6].kind == Kind::Ptr(rs) && ptr_off(f, rs, os, s.gpr[6]) && a.gpr[6].range.lo <= os <= a.gpr[6].range.hi
            && os + k * eb <= a.gpr[6].range.hi + a.gpr[1].range.hi * eb && a.gpr[6].range.hi + a.gpr[1].range.hi * eb <= i128_max(),
        a1.gpr == (if movs {
            a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], eb as int)).update(1, cst(Width::W8, 0)).update(6, rep_adv(a.gpr[6], a.gpr[1], eb as int))
        } else {
            a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], eb as int)).update(1, cst(Width::W8, 0))
        }),
    ensures ({
        let n = (k * eb) as int;
        let g = if movs {
            s.gpr.update(6, cwrap(s.gpr[6] as int + n)).update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
        } else {
            s.gpr.update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
        };
        g.len() == 16 && forall|j: int| 0 <= j < 16 ==> val_ok(f, #[trigger] a1.gpr[j], g[j])
    }),
{
    let c = a.gpr[1];
    lemma_rep_adv_ok(f, a.gpr[7], c, eb, rd, od, s.gpr[7], k);
    if movs {
        lemma_rep_adv_ok(f, a.gpr[6], c, eb, rs, os, s.gpr[6], k);
    }
    let n = (k * eb) as int;
    let g = if movs {
        s.gpr.update(6, cwrap(s.gpr[6] as int + n)).update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
    } else {
        s.gpr.update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
    };
    assert(val_ok(f, cst(Width::W8, 0), 0u64));
    assert forall|j: int| 0 <= j < 16 implies val_ok(f, #[trigger] a1.gpr[j], g[j]) by {
        assert(val_ok(f, a.gpr[j], s.gpr[j]));
    }
}

pub open spec fn rep_instr(w: Width, movs: bool) -> Instr { if movs { Instr::RepMovs { w } } else { Instr::RepStos { w } } }

/// Two runs' results: no fault, the same events, related states.
pub open spec fn rrs(e: Env, f: Frame, a1: AbsSt, s1: MState, s2: MState, i: Instr, ctx: Ctx) -> bool {
    &&& r1(e, f, a1, exec_str(ctx, i, s1)) && r1(e, f, a1, exec_str(ctx, i, s2))
    &&& r2(e, f, a1, exec_str(ctx, i, s1), exec_str(ctx, i, s2))
}

/// The registers after a `rep` (`sem_str::exec_str`).
pub open spec fn rep_g(s: MState, w: Width, movs: bool) -> Seq<u64> {
    let n = (s.gpr[1] as nat * width_bytes(w)) as int;
    if movs {
        s.gpr.update(6, cwrap(s.gpr[6] as int + n)).update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
    } else {
        s.gpr.update(7, cwrap(s.gpr[7] as int + n)).update(1, 0)
    }
}

/// The memory after a `rep`.
pub open spec fn rep_m(s: MState, w: Width, movs: bool) -> Map<u64, u8> {
    if movs {
        copy_fwd(s.mem, s.gpr[6], s.gpr[7], s.gpr[1] as nat, width_bytes(w))
    } else {
        fill_fwd(s.mem, s.gpr[7], s.gpr[1] as nat, width_bytes(w), s.gpr[0] as nat % wmod(w))
    }
}

/// The events of a `rep`.
pub open spec fn rep_ev(s: MState, w: Width, movs: bool) -> Seq<Leak> {
    let n = s.gpr[1] as nat * width_bytes(w);
    if s.gpr[1] == 0 { seq![] } else if movs { seq![Leak::Rd(s.gpr[6], n), Leak::Wr(s.gpr[7], n)] } else { seq![Leak::Wr(s.gpr[7], n)] }
}

/// One run of a `rep`.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_exec(ctx: Ctx, s: MState, w: Width, movs: bool)
    requires s.gpr.len() == 16, w != Width::W16,
        s.gpr[1] > 0 ==> (movs ==> mapped(s, s.gpr[6], s.gpr[1] as nat * width_bytes(w))) && writable(s, s.gpr[7], s.gpr[1] as nat * width_bytes(w))
            && mapped(s, s.gpr[7], s.gpr[1] as nat * width_bytes(w)) ,
    ensures exec_str(ctx, rep_instr(w, movs), s) == Some((rep_t(s, rep_g(s, w, movs), rep_m(s, w, movs)), rep_ev(s, w, movs))),
{
    if s.gpr[1] == 0 {
        lemma_wrap_id(s.gpr[6] as int);
        lemma_wrap_id(s.gpr[7] as int);
        assert(rep_g(s, w, movs) =~= s.gpr);
        assert(rep_m(s, w, movs) =~= s.mem);
        assert(rep_t(s, rep_g(s, w, movs), rep_m(s, w, movs)) == s);
    }
}

/// A public source: its bytes are claims or image bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_src_pub(e: Env, f: Frame, a: AbsSt, rs: Region, os: int, xs: u64, n: nat, lo: int, hi: int)
    requires span_at(e, f, rs, os, xs, n), all_pub(a, rs, lo, hi), lo <= os, os + n - 1 <= hi,
    ensures forall|y: u64| xs <= y < xs + n ==> #[trigger] qpub(e, f, a, y),
{
    assert forall|y: u64| xs <= y < xs + n implies #[trigger] qpub(e, f, a, y) by {
        let j = (y - xs) as int;
        assert(in_reg(e, f, rs, os + j) && addr(f, rs, os + j) == y);
        if !(rs is Image) {
            assert(pub_at(a, rs, os + j));
        }
    }
}

/// What `post_rep` gives, unfolded.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_shape(e: Env, a: AbsSt, w: Width, movs: bool)
    requires post_rep(e, a, w, movs) is Some, wf(a),
    ensures ({
        let a1 = post_rep(e, a, w, movs)->Some_0;
        let eb = width_bytes(w);
        let ebi = eb as int;
        let c = gpr(a, Gpr::Rcx);
        let di = gpr(a, Gpr::Rdi);
        let si = gpr(a, Gpr::Rsi);
        &&& w != Width::W16 && c.sec == 0 && c.kind is Num && c.range.hi >= 0 && c.range.lo >= 0
        &&& rep_reg(e, a, Gpr::Rdi, ebi, true) is Some
        &&& movs ==> rep_reg(e, a, Gpr::Rsi, ebi, false) is Some
        &&& ({
            let (rd, h) = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0;
            let rs = if movs { rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0 } else { rd };
            let p = if movs { all_pub(a, rs, si.range.lo as int, rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.1 - 1) } else { gpr(a, Gpr::Rax).sec & wmask(w) == 0 };
            let lo = di.range.lo;
            &&& a1.gpr.len() == 16 && a1.flags == a.flags && a1.xmm == a.xmm && a1.cmp == a.cmp && a1.lens == a.lens
            &&& a1.mem == (if p { a.mem } else { cut_region(a.mem, rd, lo, h as i128) })
            &&& a1.stk == (if rd is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk })
            &&& a1.gpr == (if movs {
                a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], ebi)).update(1, cst(Width::W8, 0)).update(6, rep_adv(a.gpr[6], a.gpr[1], ebi))
            } else {
                a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], ebi)).update(1, cst(Width::W8, 0))
            })
        })
    }),
{
    reveal(post_rep);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rsi) == 6 && gpr_index(Gpr::Rdi) == 7);
    let a1 = post_rep(e, a, w, movs)->Some_0;
    let ebi = width_bytes(w) as int;
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    let si = gpr(a, Gpr::Rsi);
    assert(w != Width::W16 && c.sec == 0 && c.kind is Num && c.range.hi >= 0);
    assert(rep_reg(e, a, Gpr::Rdi, ebi, true) is Some);
    assert(movs ==> rep_reg(e, a, Gpr::Rsi, ebi, false) is Some);
    let (rd, h) = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0;
    let rs = if movs { rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0 } else { rd };
    let p = if movs { all_pub(a, rs, si.range.lo as int, rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.1 - 1) } else { gpr(a, Gpr::Rax).sec & wmask(w) == 0 };
    let lo = di.range.lo;
    assert(a1.mem == (if p { a.mem } else { cut_region(a.mem, rd, lo, h as i128) }));
    assert(a1.stk == (if rd is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk }));
    assert(a1.gpr == (if movs {
        a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], ebi)).update(1, cst(Width::W8, 0)).update(6, rep_adv(a.gpr[6], a.gpr[1], ebi))
    } else {
        a.gpr.update(7, rep_adv(a.gpr[7], a.gpr[1], ebi)).update(1, cst(Width::W8, 0))
    }));
}

/// The destination pointer's region and offsets, in two runs.
pub open spec fn rep_sp_d(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, od1: int, od2: int) -> bool {
    let eb = width_bytes(w);
    let ebi = eb as int;
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    let k = s1.gpr[1] as nat;
    let n = (k * eb) as nat;
    let xd = s1.gpr[7];
    let (rd, h) = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0;
    &&& s1.gpr[1] == s2.gpr[1] && s1.gpr[7] == s2.gpr[7] && od1 + k * eb <= h && od2 + k * eb <= h && h <= i128_max()
    &&& di.kind == Kind::Ptr(rd) && c.kind is Num && c.range.lo <= k <= c.range.hi
    &&& di.range.hi + c.range.hi * ebi <= i128_max()
    &&& ptr_off(f, rd, od1, xd) && ptr_off(f, rd, od2, xd) && di.range.lo <= od1 <= di.range.hi && di.range.lo <= od2 <= di.range.hi
    &&& od1 + k * eb <= di.range.hi + c.range.hi * ebi && od2 + k * eb <= di.range.hi + c.range.hi * ebi
    &&& n > 0 ==> wreg(e, rd) && span_at(e, f, rd, od1, xd, n) && span_at(e, f, rd, od2, xd, n)
        && mapped(s1, xd, n) && mapped(s2, xd, n) && writable(s1, xd, n) && writable(s2, xd, n)
}

/// The source pointer's region and offsets, in two runs.
pub open spec fn rep_sp_s(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, os1: int, os2: int) -> bool {
    let eb = width_bytes(w);
    let ebi = eb as int;
    let c = gpr(a, Gpr::Rcx);
    let si = gpr(a, Gpr::Rsi);
    let k = s1.gpr[1] as nat;
    let n = (k * eb) as nat;
    let xs = s1.gpr[6];
    let (rs, hs) = rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0;
    &&& s1.gpr[6] == s2.gpr[6] && os1 + k * eb <= hs && os2 + k * eb <= hs
    &&& si.kind == Kind::Ptr(rs) && si.range.hi + c.range.hi * ebi <= i128_max()
    &&& ptr_off(f, rs, os1, xs) && ptr_off(f, rs, os2, xs) && si.range.lo <= os1 <= si.range.hi && si.range.lo <= os2 <= si.range.hi
    &&& os1 + k * eb <= si.range.hi + c.range.hi * ebi && os2 + k * eb <= si.range.hi + c.range.hi * ebi
    &&& (n > 0 ==> span_at(e, f, rs, os1, xs, n) && span_at(e, f, rs, os2, xs, n) && mapped(s1, xs, n) && mapped(s2, xs, n))
}

/// The regions and offsets of a `rep`'s pointers, in two runs.
pub open spec fn rep_sp(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, movs: bool, od1: int, od2: int, os1: int, os2: int) -> bool {
    rep_sp_d(e, f, a, s1, s2, w, od1, od2) && (movs ==> rep_sp_s(e, f, a, s1, s2, w, os1, os2))
}

/// The destination's span.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_dst(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, movs: bool) -> (r: (int, int))
    requires desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1), rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
        post_rep(e, a, w, movs) is Some,
    ensures rep_sp_d(e, f, a, s1, s2, w, r.0, r.1),
{
    lemma_rep_shape(e, a, w, movs);
    let eb = width_bytes(w);
    let ebi = eb as int;
    assert(1 <= eb);
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rdi) == 7);
    assert(c == a.gpr[1] && di == a.gpr[7]);
    assert(lanes_eq(c.sec, s1.gpr[1], s2.gpr[1]) && lanes_eq(di.sec, s1.gpr[7], s2.gpr[7]));
    assert(c.sec == 0 && di.sec == 0);
    lemma_lanes_all(s1.gpr[1], s2.gpr[1]);
    lemma_lanes_all(s1.gpr[7], s2.gpr[7]);
    let k = s1.gpr[1] as nat;
    let n = (k * eb) as nat;
    let xd = s1.gpr[7];
    assert(val_ok(f, c, s1.gpr[1]) && val_ok(f, c, s2.gpr[1]));
    crate::sound_val::lemma_win_unsigned(f, c, s1.gpr[1]);
    let rd = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0.0;
    let od1 = lemma_rep_reg(e, f, a, s1, Gpr::Rdi, eb, true, xd, k);
    let od2 = lemma_rep_reg(e, f, a, s2, Gpr::Rdi, eb, true, xd, k);
    if n > 0 {
        lemma_span_mapped(e, f, s1, rd, od1, xd, n);
        lemma_span_mapped(e, f, s2, rd, od2, xd, n);
    }
    (od1, od2)
}

/// The source's span (`rep movs`).
#[verifier::spinoff_prover]
pub proof fn lemma_rep_src(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width) -> (r: (int, int))
    requires desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1), rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
        post_rep(e, a, w, true) is Some, s1.gpr[1] == s2.gpr[1],
    ensures rep_sp_s(e, f, a, s1, s2, w, r.0, r.1),
{
    lemma_rep_shape(e, a, w, true);
    let eb = width_bytes(w);
    let ebi = eb as int;
    let c = gpr(a, Gpr::Rcx);
    let si = gpr(a, Gpr::Rsi);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rsi) == 6);
    assert(c == a.gpr[1] && si == a.gpr[6]);
    assert(lanes_eq(si.sec, s1.gpr[6], s2.gpr[6]));
    let k = s1.gpr[1] as nat;
    let n = (k * eb) as nat;
    let xs = s1.gpr[6];
    assert(val_ok(f, c, s1.gpr[1]) && val_ok(f, c, s2.gpr[1]));
    crate::sound_val::lemma_win_unsigned(f, c, s1.gpr[1]);
    let rs = rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0;
    assert(si.sec == 0) by {
        if rep_span(e, si, c, ebi, false) is None { assert(rep_rel(e, a, Gpr::Rsi, ebi, false) is Some); }
    }
    lemma_lanes_all(s1.gpr[6], s2.gpr[6]);
    let os1 = lemma_rep_reg(e, f, a, s1, Gpr::Rsi, eb, false, xs, k);
    let os2 = lemma_rep_reg(e, f, a, s2, Gpr::Rsi, eb, false, xs, k);
    if n > 0 {
        lemma_span_mapped(e, f, s1, rs, os1, xs, n);
        lemma_span_mapped(e, f, s2, rs, os2, xs, n);
    }
    (os1, os2)
}

/// The pointers' spans.
pub proof fn lemma_rep_spans(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, movs: bool) -> (r: (int, int, int, int))
    requires desc(e, f, a, s1), desc(e, f, a, s2), rel_ok(e, f, a, s1), rel_ok(e, f, a, s2), agree(e, f, a, s1, s2),
        post_rep(e, a, w, movs) is Some,
    ensures rep_sp(e, f, a, s1, s2, w, movs, r.0, r.1, r.2, r.3),
{
    let (od1, od2) = lemma_rep_dst(e, f, a, s1, s2, w, movs);
    if movs {
        let (os1, os2) = lemma_rep_src(e, f, a, s1, s2, w);
        (od1, od2, os1, os2)
    } else {
        (od1, od2, 0int, 0int)
    }
}

/// `rep`'s memory facts, the hypotheses of the state lemmas.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_hyp(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, movs: bool, od1: int, od2: int, os1: int, os2: int)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), a.cmp is None, post_rep(e, a, w, movs) is Some,
        rep_sp(e, f, a, s1, s2, w, movs, od1, od2, os1, os2),
    ensures ({
        let a1 = post_rep(e, a, w, movs)->Some_0;
        let eb = width_bytes(w);
        let ebi = eb as int;
        let c = gpr(a, Gpr::Rcx);
        let di = gpr(a, Gpr::Rdi);
        let si = gpr(a, Gpr::Rsi);
        let (rd, h) = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0;
        let rs = if movs { rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0 } else { rd };
        let p = if movs { all_pub(a, rs, si.range.lo as int, rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.1 - 1) } else { gpr(a, Gpr::Rax).sec & wmask(w) == 0 };
        rep_hyp(e, f, a, s1, s2, a1, rep_m(s1, w, movs), rep_m(s2, w, movs), rd, od1, od2, s1.gpr[7], (s1.gpr[1] as nat * eb) as nat,
            di.range.lo, h, p)
    }),
{
    lemma_rep_shape(e, a, w, movs);
    let eb = width_bytes(w);
    let ebi = eb as int;
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    let si = gpr(a, Gpr::Rsi);
    assert(c == a.gpr[1] && di == a.gpr[7] && si == a.gpr[6]);
    let k = s1.gpr[1] as nat;
    let n = (k * eb) as nat;
    let (xd, xs) = (s1.gpr[7], s1.gpr[6]);
    let rd = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0.0;
    let rs = if movs { rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0 } else { rd };
    let hs = rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.1;
    let p = if movs { all_pub(a, rs, si.range.lo as int, hs - 1) } else { gpr(a, Gpr::Rax).sec & wmask(w) == 0 };
    assert(mapped(s1, xd, n) && mapped(s2, xd, n));
    if movs {
        if p && n > 0 {
            lemma_rep_src_pub(e, f, a, rs, os1, xs, n, si.range.lo as int, hs - 1);
        }
        lemma_rep_copy_mem(e, f, a, s1, s2, xs, xd, k, eb, p);
    } else {
        let (v1, v2) = (s1.gpr[0] as nat % wmod(w), s2.gpr[0] as nat % wmod(w));
        if p {
            assert(lanes_eq(gpr(a, Gpr::Rax).sec, s1.gpr[0], s2.gpr[0]));
            lemma_trunc_lanes(gpr(a, Gpr::Rax).sec, s1.gpr[0], s2.gpr[0], w);
            lemma_lanes_all((v1) as u64, (v2) as u64);
        }
        lemma_rep_fill_mem(e, f, a, s1, s2, xd, k, eb, v1, v2, p);
    }
}

/// `rep`'s registers.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_gpr(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, w: Width, movs: bool, od1: int, od2: int, os1: int, os2: int)
    requires desc(e, f, a, s1), desc(e, f, a, s2), agree(e, f, a, s1, s2), post_rep(e, a, w, movs) is Some,
        rep_sp(e, f, a, s1, s2, w, movs, od1, od2, os1, os2),
    ensures ({
        let a1 = post_rep(e, a, w, movs)->Some_0;
        let (g1, g2) = (rep_g(s1, w, movs), rep_g(s2, w, movs));
        &&& g1.len() == 16 && g2.len() == 16
        &&& forall|j: int| 0 <= j < 16 ==> val_ok(f, #[trigger] a1.gpr[j], g1[j]) && val_ok(f, a1.gpr[j], g2[j])
        &&& forall|j: int| 0 <= j < 16 ==> lanes_eq((#[trigger] a1.gpr[j]).sec, g1[j], g2[j])
    }),
{
    lemma_rep_shape(e, a, w, movs);
    let eb = width_bytes(w);
    let ebi = eb as int;
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    let si = gpr(a, Gpr::Rsi);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rsi) == 6 && gpr_index(Gpr::Rdi) == 7);
    assert(c == a.gpr[1] && di == a.gpr[7] && si == a.gpr[6]);
    let k = s1.gpr[1] as nat;
    let rd = rep_reg(e, a, Gpr::Rdi, ebi, true)->Some_0.0;
    let rs = if movs { rep_reg(e, a, Gpr::Rsi, ebi, false)->Some_0.0 } else { rd };
    let a1 = post_rep(e, a, w, movs)->Some_0;
    assert(val_ok(f, c, s1.gpr[1]));
    lemma_rep_regs(f, a, a1, s1, movs, rd, od1, rs, os1, eb, k);
    lemma_rep_regs(f, a, a1, s2, movs, rd, od2, rs, os2, eb, k);
    let (g1, g2) = (rep_g(s1, w, movs), rep_g(s2, w, movs));
    assert forall|j: int| 0 <= j < 16 implies lanes_eq((#[trigger] a1.gpr[j]).sec, g1[j], g2[j]) by {
        assert(lanes_eq(a.gpr[j].sec, s1.gpr[j], s2.gpr[j]));
        if j == 1 || j == 7 || (movs && j == 6) {
            assert(g1[j] == g2[j]);
        }
    }
}

/// One run's `rep` keeps the stack slot at `p` when it is outside the destination's span `[rdi.lo, h)` on the stack
/// (`rel_keep::rep_hit`'s spare case; `post_rep` keeps the same slots).
#[verifier::spinoff_prover]
pub proof fn lemma_rep_spare(e: Env, f: Frame, a: AbsSt, s: MState, u: MState, w: Width, movs: bool, ctx: Ctx, t: MState, l: Seq<Leak>,
    p: i128)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), post_rep(e, a, w, movs) is Some, s.gpr.len() == 16,
        u.gpr == s.gpr, u.mem == s.mem, u.wr == s.wr, exec_str(ctx, rep_instr(w, movs), u) == Some((t, l)),
        in_reg(e, f, Region::Stack, p as int), in_reg(e, f, Region::Stack, p + 7),
        rep_reg(e, a, Gpr::Rdi, width_bytes(w) as int, true) matches Some((r, h))
            && !(r is Stack && p < h && gpr(a, Gpr::Rdi).range.lo < p + 8),
    ensures read64(t, addr(f, Region::Stack, p as int)) == read64(s, addr(f, Region::Stack, p as int)),
{
    lemma_rep_shape(e, a, w, movs);
    let eb = width_bytes(w);
    assert(1 <= eb <= 8);
    assert(gpr_index(Gpr::Rcx) == 1 && gpr_index(Gpr::Rsi) == 6 && gpr_index(Gpr::Rdi) == 7);
    let k = s.gpr[1] as nat;
    let n = (k * eb) as nat;
    let x = s.gpr[7];
    let (r, h) = rep_reg(e, a, Gpr::Rdi, eb as int, true)->Some_0;
    let lo = gpr(a, Gpr::Rdi).range.lo;
    let sl = (p, a.gpr[0]);
    if k == 0 {
        assert(t == u);
    } else {
        assert(n > 0) by (nonlinear_arith) requires k > 0, eb >= 1, n == k * eb;
        let o = lemma_rep_reg(e, f, a, s, Gpr::Rdi, eb, true, x, k);
        lemma_span_mapped(e, f, s, r, o, x, n);
        lemma_mapped_dom(s, x, n);
        if movs {
            let os = lemma_rep_reg(e, f, a, s, Gpr::Rsi, eb, false, s.gpr[6], k);
            lemma_span_mapped(e, f, s, rep_reg(e, a, Gpr::Rsi, eb as int, false)->Some_0.0, os, s.gpr[6], n);
            lemma_copy_props(s.mem, s.gpr[6], x, k, eb);
        } else {
            lemma_fill_props(s.mem, x, k, eb, s.gpr[0] as nat % wmod(w));
        }
        lemma_rep_exec(ctx, u, w, movs);
        let m = rep_m(s, w, movs);
        assert(rep_m(u, w, movs) == m);
        assert(t == rep_t(u, rep_g(u, w, movs), m));
        lemma_rep_kept(e, f, s, m, r, o, x, n, lo, h, sl);
        assert(read64(t, addr(f, Region::Stack, p as int)) == read64(MState { mem: m, ..s }, addr(f, Region::Stack, p as int)));
    }
}

/// `rep movs` / `rep stos` in a pair of related runs.
#[verifier::spinoff_prover]
pub proof fn lemma_op_rep(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, nx: u64, ctx: Ctx, w: Width, movs: bool)
    requires pr(e, f, a, s1, s2, nx), post_rep(e, a, w, movs) is Some,
    ensures rrs(e, f, post_rep(e, a, w, movs)->Some_0, s1, s2, rep_instr(w, movs), ctx),
{
    hide(crate::sound::cmp_ok);
    let (od1, od2, os1, os2) = lemma_rep_spans(e, f, a, s1, s2, w, movs);
    lemma_rep_hyp(e, f, a, s1, s2, w, movs, od1, od2, os1, os2);
    lemma_rep_gpr(e, f, a, s1, s2, w, movs, od1, od2, os1, os2);
    lemma_rep_shape(e, a, w, movs);
    let a1 = post_rep(e, a, w, movs)->Some_0;
    let eb = width_bytes(w);
    let c = gpr(a, Gpr::Rcx);
    let di = gpr(a, Gpr::Rdi);
    let (rd, h) = rep_reg(e, a, Gpr::Rdi, eb as int, true)->Some_0;
    let n = (s1.gpr[1] as nat * eb) as nat;
    let p = if movs { all_pub(a, if movs { rep_reg(e, a, Gpr::Rsi, eb as int, false)->Some_0.0 } else { rd },
        gpr(a, Gpr::Rsi).range.lo as int, rep_reg(e, a, Gpr::Rsi, eb as int, false)->Some_0.1 - 1) } else { gpr(a, Gpr::Rax).sec & wmask(w) == 0 };
    let (g1, g2) = (rep_g(s1, w, movs), rep_g(s2, w, movs));
    let (m1, m2) = (rep_m(s1, w, movs), rep_m(s2, w, movs));
    lemma_rep_desc(e, f, a, s1, a1, g1, m1, rd, od1, s1.gpr[7], n, di.range.lo, h);
    lemma_rep_desc(e, f, a, s2, a1, g2, m2, rd, od2, s1.gpr[7], n, di.range.lo, h);
    lemma_rep_agree(e, f, a, s1, s2, a1, g1, g2, m1, m2, rd, od1, od2, s1.gpr[7], n, di.range.lo, h, p);
    lemma_rep_exec(ctx, s1, w, movs);
    lemma_rep_exec(ctx, s2, w, movs);
}

} // verus!
