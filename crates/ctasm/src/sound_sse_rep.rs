//! `rep movs` / `rep stos` (B3e): for a pair of runs related at `a`, `sem_str::exec_str` of each does not fault, leaves a
//! state `judge_sse::post_rep` describes, and the two runs leak the same events and stay related.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, loaded};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, set_gpr, span_ok, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{imax0, rep_adv, rep_elt, rep_span};
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, read64, wrap, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{le_bytes, mapped, put_bytes, wrap as cwrap};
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
        }
    }
    o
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
        a1.stk == (if r is Stack { a.stk.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)) } else { a.stk }),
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

} // verus!
