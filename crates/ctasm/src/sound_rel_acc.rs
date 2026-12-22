//! CT-ASM NUM-R4 (docs/design/ct-asm.md §15.3, §15.4): the relational memory rule is sound. `rel::rel_ok` is revealed
//! here (a `sound_rel*` file, R-A3) and only to read one fact (`lemma_unit_holds`) or to move the facts to a state with
//! the same registers, slots and memory (`lemma_rel_ok_same`).
//! - `lemma_span_rel`: an access `span_rel` allows lies inside the stack or view `k`, at the offset the facts bound.
//! - `lemma_rep_rel`: a `rep` extent `rep_rel` allows stays inside its region.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{rep_end, rep_rel, rep_wok};
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::comb_ok;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::ea;
#[cfg(verus_keep_ghost)]
use crate::seed::{user_top, wrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::{lemma_span_stack, lemma_span_view, span_at, wreg};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::lemma_fm_comb;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_mod_multiples_vanish, lemma_small_mod};
use vstd::prelude::*;

verus! {

/// A fact `unit_got` gives holds.
pub proof fn lemma_unit_holds(e: Env, f: Frame, a: AbsSt, s: MState, g: Fact)
    requires rel_ok(e, f, a, s), unit_got(a.rel, g),
    ensures holds(nu(e, f, a, s), g),
{
    reveal(rel_ok);
    let (i1, i2, l2) = choose|i1: int, i2: int, l2: int| 0 <= i1 < a.rel.facts.len() && 0 <= i2 < a.rel.facts.len()
        && (l2 == 0 || l2 == 1) && #[trigger] comb_ok(a.rel.facts[i1], a.rel.facts[i2], g, 1, l2);
    assert(holds(nu(e, f, a, s), a.rel.facts[i1]));
    assert(holds(nu(e, f, a, s), a.rel.facts[i2]));
    lemma_fm_comb(nu(e, f, a, s), a.rel.facts[i1], a.rel.facts[i2], g, 1, l2);
}


/// A description and an agreement read no facts, so a state's facts can change under them (`pop`: R-A1).
pub proof fn lemma_desc_rel(e: Env, f: Frame, a: AbsSt, r: NumRelS, s: MState)
    requires desc(e, f, a, s),
    ensures desc(e, f, with_rel(a, r), s),
{
    assert forall|j: int| 0 <= j < a.stk.len() implies slot_ok(e, f, #[trigger] with_rel(a, r).stk[j], s) by {}
}

pub proof fn lemma_agree_rel(e: Env, f: Frame, a: AbsSt, r: NumRelS, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2),
    ensures agree(e, f, with_rel(a, r), s1, s2),
{
    let b = with_rel(a, r);
    assert forall|g: Region, o: int| #[trigger] pub_at(b, g, o) && in_reg(e, f, g, o) implies
        s1.mem[addr(f, g, o)] == s2.mem[addr(f, g, o)] by {
        assert(pub_at(a, g, o));
    }
}

/// The facts read only the registers, the slots and the memory.
pub proof fn lemma_rel_ok_same(e: Env, f: Frame, a: AbsSt, b: AbsSt, s: MState, t: MState)
    requires rel_ok(e, f, a, s), a.gpr == b.gpr, a.stk == b.stk, a.rel == b.rel, s.gpr == t.gpr, s.mem == t.mem,
    ensures rel_ok(e, f, b, t),
{
    reveal(rel_ok);
    assert forall|v: Var| #[trigger] val(e, f, a, s, v) == val(e, f, b, t, v) by {
        if let Var::S(o) = v {
            assert(crate::seed::read64(s, addr(f, Region::Stack, o as int)) == crate::seed::read64(t, addr(f, Region::Stack, o as int)));
        }
    }
    assert(nu(e, f, a, s) =~= nu(e, f, b, t));
}

/// A number's, a stack or view pointer's representative: the value (less the region's base) less a multiple of 2^64,
/// from the window's low end up to under 2^64 above it.
proof fn lemma_rep_mod(f: Frame, v: AbsVal, x: u64) -> (k: int)
    requires v.kind is Num || (v.kind is Ptr && !(v.kind->Ptr_0 is Len)),
    ensures
        rep(f, v, x) == x - (if v.kind is Ptr { base(f, v.kind->Ptr_0) } else { 0 }) - two64() * k,
        v.range.lo <= rep(f, v, x) < v.range.lo + two64(),
{
    let bs = if v.kind is Ptr { base(f, v.kind->Ptr_0) } else { 0 };
    let y = x - bs - v.range.lo;
    lemma_fundamental_div_mod(y, two64());
    lemma_mod_bound(y, two64());
    y / two64()
}

/// An index's representative (a number or a length plus an offset): the value less a multiple of 2^64, at least the
/// window's low end.
proof fn lemma_rep_idx(f: Frame, v: AbsVal, x: u64) -> (k: int)
    requires v.kind is Num || is_len(v),
    ensures rep(f, v, x) == x - two64() * k, v.range.lo <= rep(f, v, x),
{
    if v.kind is Num {
        lemma_rep_mod(f, v, x)
    } else {
        let y = x - base(f, v.kind->Ptr_0) - v.range.lo;
        lemma_fundamental_div_mod(y, two64());
        lemma_mod_bound(y, two64());
        y / two64()
    }
}

/// `span_fact`'s linear part under a valuation, and its constant.
proof fn lemma_span_lin(e: Env, r: Region, b: Gpr, x: Option<Gpr>, s: int, c: int, nv: spec_fn(Var) -> int)
    requires 0 <= s <= 255, -0x1_0000_0000_0000_0000_0000 < c < 0x1_0000_0000_0000_0000_0000,
    ensures
        lin(nv, span_fact(e, r, b, x, s, c)) == nv(Var::G(b)) + (match x { Some(g) => s * nv(Var::G(g)), None => 0 })
            - (match r { Region::View(k) => nv(Var::L(k)), _ => 0 }),
        span_fact(e, r, b, x, s, c).c == (if r is View { c } else { c - (8 + 8 * e.seed.stack_args as int) }),
{
    let g = span_fact(e, r, b, x, s, c);
    let (y0, y1, y2) = (nv(g.t0.v), nv(g.t1.v), nv(g.t2.v));
    assert(g.t0.a == 1 && y0 == nv(Var::G(b)));
    assert(g.t0.a as int * y0 == y0) by (nonlinear_arith) requires g.t0.a as int == 1;
    let v1 = match x { Some(xr) => s * nv(Var::G(xr)), None => 0 };
    match x {
        Some(xr) => {
            assert(g.t1.a as int == s && y1 == nv(Var::G(xr)));
            assert(g.t1.a as int * y1 == s * y1) by (nonlinear_arith) requires g.t1.a as int == s;
        },
        None => {
            assert(g.t1.a == 0);
            assert(g.t1.a as int * y1 == 0) by (nonlinear_arith) requires g.t1.a as int == 0;
        },
    }
    let v2 = match r { Region::View(k) => nv(Var::L(k)), _ => 0 };
    match r {
        Region::View(k) => {
            assert(g.t2.a == -1i64 && y2 == nv(Var::L(k)));
            assert(g.t2.a as int * y2 == -y2) by (nonlinear_arith) requires g.t2.a as int == -1;
        },
        _ => {
            assert(g.t2.a == 0);
            assert(g.t2.a as int * y2 == 0) by (nonlinear_arith) requires g.t2.a as int == 0;
        },
    }
    assert(lin(nv, g) == g.t0.a as int * y0 + g.t1.a as int * y1 + g.t2.a as int * y2);
}

/// `span_lo_fact`'s linear part under a valuation, and its constant.
proof fn lemma_span_lo_lin(e: Env, r: Region, b: Gpr, x: Option<Gpr>, s: int, d: int, nv: spec_fn(Var) -> int)
    requires 0 <= s <= 255, small80(d), small80(reg_lo(e, r)),
    ensures
        lin(nv, span_lo_fact(e, r, b, x, s, d)) == -nv(Var::G(b)) - (match x { Some(g) => s * nv(Var::G(g)), None => 0 }),
        span_lo_fact(e, r, b, x, s, d).c == reg_lo(e, r) - d,
{
    let g = span_lo_fact(e, r, b, x, s, d);
    let (y0, y1, y2) = (nv(g.t0.v), nv(g.t1.v), nv(g.t2.v));
    assert(g.t0.a as int * y0 == -y0) by (nonlinear_arith) requires g.t0.a as int == -1;
    match x {
        Some(xr) => {
            assert(g.t1.a as int == -s && y1 == nv(Var::G(xr)));
            assert(g.t1.a as int * y1 == -(s * y1)) by (nonlinear_arith) requires g.t1.a as int == -s;
        },
        None => {
            assert(g.t1.a as int * y1 == 0) by (nonlinear_arith) requires g.t1.a as int == 0;
        },
    }
    assert(g.t2.a as int * y2 == 0) by (nonlinear_arith) requires g.t2.a as int == 0;
    assert(lin(nv, g) == g.t0.a as int * y0 + g.t1.a as int * y1 + g.t2.a as int * y2);
}

/// The offset of an access at `m` (base and index registers): `G(b) + s*G(x) + d` in `s`.
pub open spec fn span_off(f: Frame, a: AbsSt, s: MState, m: Mem) -> int {
    let p = a.gpr[gpr_index(m.base->Some_0) as int];
    let gb = rep(f, p, s.gpr[gpr_index(m.base->Some_0) as int]);
    let gq = match m.index { Some(xr) => rep(f, a.gpr[gpr_index(xr) as int], s.gpr[gpr_index(xr) as int]), None => 0 };
    gb + m.scale as int * gq + m.disp as int
}

/// What the facts and the windows give of `span_off`.
#[verifier::spinoff_prover]
proof fn lemma_span_rel_fact(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, n: nat, w: bool)
    requires frame_ok(e, f, s), a.gpr.len() == 16, rel_ok(e, f, a, s), span_rel(e, a, m, n, w) is Some,
    ensures ({
        let (r, rg) = span_rel(e, a, m, n, w)->Some_0;
        let off = span_off(f, a, s, m);
        &&& m.base is Some && !m.rip && a.gpr[gpr_index(m.base->Some_0) as int].kind == Kind::Ptr(r) && (ea_i0(a.gpr, m).kind is Num || is_len(ea_i0(a.gpr, m)))
        &&& rel_reg(e, r, w) && n > 0 && rg.lo <= off && rg.hi == reg_top(e, r) - n && rg.hi + n <= i128_max() && reg_lo(e, r) <= rg.lo
        &&& r is Stack ==> off + n <= 8 + 8 * e.seed.stack_args as int
        &&& r matches Region::View(k) ==> k < f.views.len() && off + n <= f.views[k as int].1
    }),
{
    reveal(span_rel);
    let b = m.base->Some_0;
    let p = ea_b0(a.gpr, m);
    let q = ea_i0(a.gpr, m);
    let r = p.kind->Ptr_0;
    let sc = m.scale as int;
    let g = span_fact(e, r, b, m.index, sc, m.disp as int + n as int);
    lemma_unit_holds(e, f, a, s, g);
    let nv = nu(e, f, a, s);
    lemma_span_lin(e, r, b, m.index, sc, m.disp as int + n as int, nv);
    lemma_rep_mod(f, p, s.gpr[gpr_index(b) as int]);
    assert(nv(Var::G(b)) == rep(f, p, s.gpr[gpr_index(b) as int]));
    let gq = match m.index { Some(xr) => rep(f, q, s.gpr[gpr_index(xr) as int]), None => 0 };
    if let Some(xr) = m.index {
        lemma_rep_idx(f, q, s.gpr[gpr_index(xr) as int]);
        assert(nv(Var::G(xr)) == gq);
    }
    assert(q.range.lo <= gq);
    assert(sc * gq >= sc * q.range.lo) by (nonlinear_arith) requires sc >= 0, gq >= q.range.lo;
    let d = m.disp as int;
    let gb = nv(Var::G(b));
    let off = span_off(f, a, s, m);
    assert(off == gb + sc * gq + d);
    let lw = p.range.lo + sc * q.range.lo + d;
    let lo = if reg_lo(e, r) <= lw { lw } else { reg_lo(e, r) };
    let hi = reg_top(e, r) - n;
    let rg = span_rel(e, a, m, n, w)->Some_0.1;
    assert(reg_lo(e, r) <= lo <= hi && hi <= two64());
    assert(rg.lo as int == lo && rg.hi as int == hi);
    if reg_lo(e, r) <= lw {
        assert(lw <= off);
    } else {
        let gl = span_lo_fact(e, r, b, m.index, sc, d);
        lemma_unit_holds(e, f, a, s, gl);
        lemma_span_lo_lin(e, r, b, m.index, sc, d, nv);
        assert(holds(nv, gl));
        assert(reg_lo(e, r) <= off);
    }
    assert(lo <= off);
    assert(holds(nv, g));
    let v1 = match m.index { Some(xr) => sc * nv(Var::G(xr)), None => 0 };
    assert(v1 == sc * gq);
    if let Region::View(k) = r {
        assert(nv(Var::L(k)) == f.views[k as int].1);
        assert(lin(nv, g) == gb + sc * gq - f.views[k as int].1);
        assert(g.c == d + n);
        assert(off + n <= f.views[k as int].1);
    } else {
        assert(lin(nv, g) == gb + sc * gq);
        assert(g.c == d + n - (8 + 8 * e.seed.stack_args as int));
        assert(off + n <= 8 + 8 * e.seed.stack_args as int);
    }
}

/// The address `ea` gives is the region's base plus `span_off`, modulo 2^64.
#[verifier::spinoff_prover]
proof fn lemma_span_rel_addr(f: Frame, a: AbsSt, s: MState, m: Mem, next: u64, r: Region)
    requires a.gpr.len() == 16, s.gpr.len() == 16, m.base is Some, !m.rip, a.gpr[gpr_index(m.base->Some_0) as int].kind == Kind::Ptr(r),
        !(r is Len), ea_i0(a.gpr, m).kind is Num || is_len(ea_i0(a.gpr, m)),
    ensures ea(s, m, next) == crate::sem_core::wrap(base(f, r) + span_off(f, a, s, m)),
{
    let b = m.base->Some_0;
    let p = a.gpr[gpr_index(b) as int];
    let q = ea_i0(a.gpr, m);
    let sc = m.scale as int;
    let d = m.disp as int;
    let bs = base(f, r);
    let xb = s.gpr[gpr_index(b) as int] as int;
    let kb = lemma_rep_mod(f, p, s.gpr[gpr_index(b) as int]);
    let gb = rep(f, p, s.gpr[gpr_index(b) as int]);
    let xq: int = match m.index { Some(xr) => s.gpr[gpr_index(xr) as int] as int, None => 0 };
    let gq = match m.index { Some(xr) => rep(f, q, s.gpr[gpr_index(xr) as int]), None => 0 };
    let kq = match m.index { Some(xr) => lemma_rep_idx(f, q, s.gpr[gpr_index(xr) as int]), None => 0 };
    assert(gq == xq - two64() * kq);
    let off = span_off(f, a, s, m);
    assert(off == gb + sc * gq + d);
    let y = xb + xq * sc + d;
    let kk = kb + sc * kq;
    assert(y == two64() * kk + (bs + off)) by (nonlinear_arith)
        requires off == gb + sc * gq + d, gb == xb - bs - two64() * kb, gq == xq - two64() * kq, y == xb + xq * sc + d,
            kk == kb + sc * kq;
    lemma_mod_multiples_vanish(kk, bs + off, two64());
    if m.index is None {
        assert(xq * m.scale as int == 0);
    }
    assert(ea(s, m, next) == crate::sem_core::wrap(y));
}

/// `span_rel` implies the access lies inside view `k` (or the frame), at the address `ea` gives.
#[verifier::spinoff_prover]
pub proof fn lemma_span_rel(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool) -> (o: int)
    requires frame_ok(e, f, s), a.gpr.len() == 16, rel_ok(e, f, a, s), span_rel(e, a, m, n, w) is Some,
    ensures ({
        let (r, rg) = span_rel(e, a, m, n, w)->Some_0;
        let x = ea(s, m, wrap(f.b + nx));
        &&& ptr_off(f, r, o, x) && rg.lo <= o <= rg.hi && rg.hi + n <= i128_max()
        &&& span_at(e, f, r, o, x, n)
        &&& w ==> wreg(e, r)
    }),
{
    let (r, rg) = span_rel(e, a, m, n, w)->Some_0;
    lemma_span_rel_fact(e, f, a, s, m, n, w);
    let o = span_off(f, a, s, m);
    let x = ea(s, m, wrap(f.b + nx));
    lemma_span_rel_addr(f, a, s, m, wrap(f.b + nx), r);
    match r {
        Region::View(k) => {
            assert(f.views[k as int] == f.views[k as int]);
            assert(f.views[k as int].0 + f.views[k as int].1 <= two64());
        },
        _ => {},
    }
    lemma_small_mod((base(f, r) + o) as nat, two64() as nat);
    lemma_wrap_id(base(f, r) + o);
    assert(ptr_off(f, r, o, x));
    match r {
        Region::View(k) => lemma_span_view(e, f, s, k, o, x, n),
        _ => lemma_span_stack(e, f, s, o, o + n, o, x, n),
    }
    o
}

/// `pr`'s representative is the offset its window holds (the window under 2^64 wide).
proof fn lemma_rep_off(f: Frame, p: AbsVal, x: u64, o: int)
    requires p.kind is Ptr, !(p.kind->Ptr_0 is Len), ptr_off(f, p.kind->Ptr_0, o, x), p.range.lo <= o <= p.range.hi,
        p.range.hi < p.range.lo + two64(),
    ensures rep(f, p, x) == o,
{
    let bs = base(f, p.kind->Ptr_0);
    let kp = lemma_rep_mod(f, p, x);
    lemma_fundamental_div_mod(bs + o, two64());
    lemma_mod_bound(bs + o, two64());
    let mm = two64();
    let t = -((bs + o) / mm) - kp;
    let rp = rep(f, p, x);
    assert(x as int == (bs + o) % mm);
    assert(rp - o == mm * t) by (nonlinear_arith)
        requires rp == x - bs - mm * kp, x == (bs + o) % mm, bs + o == mm * ((bs + o) / mm) + (bs + o) % mm, t == -((bs + o) / mm) - kp;
    if t >= 1 {
        assert(mm * t >= mm) by (nonlinear_arith) requires t >= 1, mm > 0;
    } else if t <= -1 {
        assert(mm * t <= -mm) by (nonlinear_arith) requires t <= -1, mm > 0;
    }
}

/// The facts give `o + eb*k` under the region's end.
#[verifier::spinoff_prover]
proof fn lemma_rep_rel_fact(e: Env, f: Frame, a: AbsSt, s: MState, pr: Gpr, eb: nat, wr: bool, o: int, k: nat)
    requires frame_ok(e, f, s), a.gpr.len() == 16, rel_ok(e, f, a, s), 1 <= eb <= 8, rep_rel(e, a, pr, eb as int, wr) is Some,
        rep(f, gpr(a, pr), s.gpr[gpr_index(pr) as int]) == o, rep(f, gpr(a, Gpr::Rcx), s.gpr[1]) == k,
    ensures ({
        let r = gpr(a, pr).kind->Ptr_0;
        &&& r is Stack ==> o + eb * k <= 8 + 8 * e.seed.stack_args as int
        &&& r matches Region::View(kk) ==> kk < f.views.len() && o + eb * k <= f.views[kk as int].1
    }),
{
    let r = gpr(a, pr).kind->Ptr_0;
    let g = span_fact(e, r, pr, Some(Gpr::Rcx), eb as int, 0);
    lemma_unit_holds(e, f, a, s, g);
    let nv = nu(e, f, a, s);
    lemma_span_lin(e, r, pr, Some(Gpr::Rcx), eb as int, 0, nv);
    assert(gpr_index(Gpr::Rcx) == 1);
    assert(nv(Var::G(pr)) == o && nv(Var::G(Gpr::Rcx)) == k);
    if let Region::View(kk) = r {
        assert(nv(Var::L(kk)) == f.views[kk as int].1);
    }
}

/// A `rep` extent `rep_rel` bounds (`k` elements of `eb` bytes at the pointer in `pr`) stays in its region.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_rel(e: Env, f: Frame, a: AbsSt, s: MState, pr: Gpr, eb: nat, wr: bool, x: u64, k: nat) -> (o: int)
    requires frame_ok(e, f, s), a.gpr.len() == 16, rel_ok(e, f, a, s), 1 <= eb <= 8, rep_rel(e, a, pr, eb as int, wr) is Some,
        pr != Gpr::Rcx, x == s.gpr[gpr_index(pr) as int], k == s.gpr[1], val_ok(f, gpr(a, pr), x),
        gpr(a, Gpr::Rcx).kind is Num, val_ok(f, gpr(a, Gpr::Rcx), s.gpr[1]), gpr(a, Gpr::Rcx).range.lo >= 0,
    ensures ({
        let (r, h) = rep_rel(e, a, pr, eb as int, wr)->Some_0;
        let p = gpr(a, pr);
        &&& p.kind == Kind::Ptr(r) && ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && o + k * eb <= h && h <= i128_max()
        &&& (k > 0 ==> span_at(e, f, r, o, x, (k * eb) as nat))
        &&& (wr ==> wreg(e, r))
    }),
{
    let p = gpr(a, pr);
    let c = gpr(a, Gpr::Rcx);
    let r = p.kind->Ptr_0;
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
    lemma_rep_off(f, p, x, o);
    crate::sound_rel::lemma_rep_num(f, c, c, s.gpr[1]);
    crate::sound_val::lemma_win_val(f, c, s.gpr[1]);
    assert(rep(f, c, s.gpr[1]) == k);
    lemma_rep_rel_fact(e, f, a, s, pr, eb, wr, o, k);
    let n = k * eb;
    assert(n == eb * k) by (nonlinear_arith) requires n == k * eb;
    if let Region::View(kk) = r {
        assert(f.views[kk as int] == f.views[kk as int]);
        assert(f.views[kk as int].0 + f.views[kk as int].1 <= two64());
    }
    if k > 0 {
        assert(n > 0) by (nonlinear_arith) requires k > 0, eb >= 1, n == k * eb;
        match r {
            Region::View(kk) => lemma_span_view(e, f, s, kk, o, x, n as nat),
            _ => lemma_span_stack(e, f, s, o, o + n, o, x, n as nat),
        }
    }
    o
}

/// Facts that hold cut an end `o + k*eb` stays under to one it still stays under.
proof fn lemma_rep_end_ind(nv: spec_fn(Var) -> int, fs: Seq<Fact>, pr: Gpr, eb: int, o: int, k: int, h: int)
    requires forall|j: int| 0 <= j < fs.len() ==> holds(nv, #[trigger] fs[j]), nv(Var::G(pr)) == o, nv(Var::G(Gpr::Rcx)) == k,
        o + k * eb <= h,
    ensures o + k * eb <= rep_end(fs, pr, eb, h) <= h,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let g = fs.last();
        assert forall|j: int| 0 <= j < fs.drop_last().len() implies holds(nv, #[trigger] fs.drop_last()[j]) by { assert(holds(nv, fs[j])); }
        lemma_rep_end_ind(nv, fs.drop_last(), pr, eb, o, k, h);
        assert(holds(nv, fs[fs.len() - 1]));
        if g.t0.v == Var::G(pr) && g.t0.a == 1 && g.t1.v == Var::G(Gpr::Rcx) && g.t1.a == eb && g.t2.a == 0 {
            let z = nv(g.t2.v);
            assert(g.t0.a as int * o == o) by (nonlinear_arith) requires g.t0.a as int == 1;
            assert(g.t1.a as int * k == k * eb) by (nonlinear_arith) requires g.t1.a as int == eb;
            assert(g.t2.a as int * z == 0) by (nonlinear_arith) requires g.t2.a as int == 0;
        }
    }
}

/// Rule REP-END: a `rep` extent under `h` is under the end the state's facts cut `h` to.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_end(e: Env, f: Frame, a: AbsSt, s: MState, pr: Gpr, eb: nat, x: u64, k: nat, o: int, h: int)
    requires a.gpr.len() == 16, rel_ok(e, f, a, s), rep_wok(a, pr), pr != Gpr::Rcx, x == s.gpr[gpr_index(pr) as int], k == s.gpr[1],
        ptr_off(f, gpr(a, pr).kind->Ptr_0, o, x), gpr(a, pr).range.lo <= o <= gpr(a, pr).range.hi,
        gpr(a, Gpr::Rcx).kind is Num, val_ok(f, gpr(a, Gpr::Rcx), s.gpr[1]), gpr(a, Gpr::Rcx).range.lo >= 0, o + k * eb <= h,
    ensures o + k * eb <= rep_end(a.rel.facts, pr, eb as int, h) <= h,
{
    let c = gpr(a, Gpr::Rcx);
    lemma_rep_off(f, gpr(a, pr), x, o);
    crate::sound_rel::lemma_rep_num(f, c, c, s.gpr[1]);
    crate::sound_val::lemma_win_val(f, c, s.gpr[1]);
    assert(gpr_index(Gpr::Rcx) == 1);
    let nv = nu(e, f, a, s);
    assert(nv(Var::G(pr)) == o && nv(Var::G(Gpr::Rcx)) == k);
    reveal(rel_ok);
    lemma_rep_end_ind(nv, a.rel.facts, pr, eb as int, o, k as int, h);
}

} // verus!
