//! Inference's state normaliser (docs/design/ct-asm.md §6.3): a store cuts every interval of its region in two
//! (`taint_ops::cut_ivs`, empty pieces kept) and adds one interval per byte, so along a path of `k` stores a state's
//! claims grow as `2^k`. `infer` keeps each state it records in this form instead: per region, the public claims as
//! sorted, disjoint, non-adjacent, non-empty intervals (a secret or empty interval claims nothing, `pub_at`). Like
//! `infer`, unproved beyond termination and memory safety: `judge::check_cert` validates the entries it yields.
//!
//! The relational part (CT-ASM NUM-I, docs/design/ct-asm.md §15.3): a successor's facts (`rel::rel_post`) are closed
//! by one Fourier-Motzkin round (`close_x`) before infer records or joins them, and a joined or widened `Num` window
//! `2^64` or wider is re-normalised to the unsigned range (`wide_x`, NUM-W's R-W5).
use crate::rel::{Cong, Fact, NumRel, Term, Var};
#[cfg(verus_keep_ghost)]
use crate::rel_x::fact_wf;
use crate::rel_x::{comb_x, eq_var, fact_wf_x, has_fact, p2_x};
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// `ivs` (sorted, disjoint, non-adjacent) with `[lo, hi)` added, merged with every interval it overlaps or touches.
fn add_iv(ivs: &Vec<(i128, i128, bool)>, lo: i128, hi: i128) -> (r: Vec<(i128, i128, bool)>) {
    let mut r: Vec<(i128, i128, bool)> = Vec::new();
    let (mut lo, mut hi) = (lo, hi);
    let mut placed = false;
    let mut k = 0;
    while k < ivs.len()
        invariant k <= ivs.len(),
        decreases ivs.len() - k,
    {
        let (a, b, _) = ivs[k];
        if b < lo {
            r.push((a, b, false));
        } else if hi < a {
            if !placed { r.push((lo, hi, false)); placed = true; }
            r.push((a, b, false));
        } else {
            if a < lo { lo = a; }
            if b > hi { hi = b; }
        }
        k += 1;
    }
    if !placed { r.push((lo, hi, false)); }
    r
}

/// A value whose range is empty (`lo > hi`: no run of the branch that refined it) as a point range above it under
/// `taint_ops::le_range`: `[lo, lo]`, or `[hi, hi]` where `lo` is no 64-bit number.
fn point_x(v: AbsVal) -> AbsVal {
    if v.range.lo <= v.range.hi { return v; }
    let p = if 0 <= v.range.lo && v.range.lo < 0x1_0000_0000_0000_0000i128 { v.range.lo } else { v.range.hi };
    AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: p, hi: p, lt: v.range.lt } }
}

/// `s` with every empty register and stack-slot range made a point (`point_x`): a state a refinement left empty
/// describes no run, and recorded as it is it would fail `ranges_ok`; the point state is above it under `le`.
pub fn points_x(s: AbsState) -> (r: AbsState) {
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut k = 0;
    while k < s.gpr.len()
        invariant k <= s.gpr.len(),
        decreases s.gpr.len() - k,
    {
        gpr.push(point_x(s.gpr[k]));
        k += 1;
    }
    let mut stk: Vec<(i128, AbsVal)> = Vec::new();
    let mut k = 0;
    while k < s.stk.len()
        invariant k <= s.stk.len(),
        decreases s.stk.len() - k,
    {
        stk.push((s.stk[k].0, point_x(s.stk[k].1)));
        k += 1;
    }
    AbsState { gpr, flags: s.flags, xmm: s.xmm, mem: s.mem, stk, cmp: s.cmp, depth: s.depth, lens: s.lens, rel: s.rel }
}

/// `s` with its region claims in normal form; the registers, flags, stack slots and the rest are moved unchanged.
pub fn norm_x(s: AbsState) -> (r: AbsState) {
    let mut mem: Vec<RegionTaint> = Vec::new();
    let mut i = 0;
    while i < s.mem.len()
        invariant i <= s.mem.len(),
        decreases s.mem.len() - i,
    {
        let r = s.mem[i].region;
        let mut j = 0;
        while j < mem.len() && mem[j].region != r
            invariant j <= mem.len(),
            decreases mem.len() - j,
        {
            j += 1;
        }
        let mut ivs = if j < mem.len() { mem.remove(j).ivs } else { Vec::new() };
        let mut q = 0;
        while q < s.mem[i].ivs.len()
            invariant q <= s.mem[i as int].ivs.len(), i < s.mem.len(),
            decreases s.mem[i as int].ivs.len() - q,
        {
            let (lo, hi, sec) = s.mem[i].ivs[q];
            if !sec && lo < hi { ivs = add_iv(&ivs, lo, hi); }
            q += 1;
        }
        if ivs.len() > 0 { mem.push(RegionTaint { region: r, ivs }); }
        i += 1;
    }
    AbsState { gpr: s.gpr, flags: s.flags, xmm: s.xmm, mem, stk: s.stk, cmp: s.cmp, depth: s.depth, lens: s.lens, rel: s.rel }
}

// ---- the relational part (NUM-I) ----

/// At most this many facts in a state infer records: `rel_post` keeps them and adds an instruction's few, and
/// `check_cert`'s successor test (`rel_x::got_x`) reads at most 64 (ruling NUM-I-2).
pub const REL_CAP: usize = 48;

/// `l * a` for the small multiplier and coefficient a combination uses.
fn mul_small(l: i64, a: i64) -> (r: i128)
    requires 0 <= l <= 0x1_0000, -0x1_0000 <= a <= 0x1_0000,
    ensures r == l * a, -0x1_0000_0000 <= r <= 0x1_0000_0000,
{
    proof { assert(-0x1_0000_0000 <= l * a <= 0x1_0000_0000) by (nonlinear_arith) requires 0 <= l <= 0x1_0000, -0x1_0000 <= a <= 0x1_0000; }
    (l as i128) * (a as i128)
}

/// `l * c` for a combination's multiplier and a fact's constant.
fn mul_c(l: i64, c: i128) -> (r: i128)
    requires 0 <= l <= 0x1_0000, -0x40_0000_0000_0000_0000 < c < 0x40_0000_0000_0000_0000,
    ensures r == l * c, -0x100_0000_0000_0000_0000_0000 <= r <= 0x100_0000_0000_0000_0000_0000,
{
    proof {
        assert(-0x100_0000_0000_0000_0000_0000 <= l * c <= 0x100_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires 0 <= l <= 0x1_0000, -0x40_0000_0000_0000_0000 < c < 0x40_0000_0000_0000_0000;
    }
    (l as i128) * c
}

fn gcd_u(x: u64, y: u64) -> (r: u64)
    requires x >= 1,
    ensures r >= 1,
{
    let (mut a, mut b) = (x, y);
    while b != 0
        invariant a >= 1,
        decreases b,
    {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn term_at(f: Fact, p: usize) -> (t: Term)
    ensures fact_wf(f) ==> -0x1_0000 <= t.a <= 0x1_0000,
{
    if p == 0 { f.t0 } else if p == 1 { f.t1 } else { f.t2 }
}

/// `l1*f1 + l2*f2` with each variable's terms summed and the zero ones dropped, when one to three are left (none: a
/// constant fact, which says nothing of a run) and the result is within `fact_wf`'s bounds.
fn comb_fact(f1: Fact, f2: Fact, l1: i64, l2: i64) -> (r: Option<Fact>)
    requires fact_wf(f1), fact_wf(f2), 0 <= l1 <= 0x1_0000, 0 <= l2 <= 0x1_0000,
{
    let mut vs: Vec<Var> = Vec::new();
    let mut cs: Vec<i128> = Vec::new();
    let mut k: usize = 0;
    while k < 6
        invariant fact_wf(f1), fact_wf(f2), 0 <= l1 <= 0x1_0000, 0 <= l2 <= 0x1_0000, vs@.len() == cs@.len(),
            forall|q: int| 0 <= q < cs@.len() ==> -0x10_0000_0000 <= #[trigger] cs@[q] <= 0x10_0000_0000,
        decreases 6 - k,
    {
        let (t, l) = if k < 3 { (term_at(f1, k), l1) } else { (term_at(f2, k - 3), l2) };
        if t.a != 0 {
            let a = mul_small(l, t.a);
            let mut q = 0;
            while q < vs.len() && !eq_var(vs[q], t.v)
                invariant q <= vs@.len(),
                decreases vs.len() - q,
            {
                q += 1;
            }
            if q < vs.len() {
                let x = cs[q];
                if x < -0x8_0000_0000 || x > 0x8_0000_0000 { return None; }
                cs.set(q, x + a);
            } else {
                vs.push(t.v);
                cs.push(a);
            }
        }
        k += 1;
    }
    let mut ts: Vec<Term> = Vec::new();
    let mut q = 0;
    while q < vs.len()
        invariant vs@.len() == cs@.len(), q <= vs@.len(),
        decreases vs.len() - q,
    {
        let x = cs[q];
        if x != 0 {
            if x < -0x1_0000 || x > 0x1_0000 { return None; }
            ts.push(Term { v: vs[q], a: x as i64 });
        }
        q += 1;
    }
    if ts.len() == 0 || ts.len() > 3 { return None; }
    let c = mul_c(l1, f1.c) + mul_c(l2, f2.c);
    if c <= -0x40_0000_0000_0000_0000 || c >= 0x40_0000_0000_0000_0000 { return None; }
    let z = Term { v: Var::L(0), a: 0 };
    let t0 = if ts.len() > 0 { ts[0] } else { z };
    let t1 = if ts.len() > 1 { ts[1] } else { z };
    let t2 = if ts.len() > 2 { ts[2] } else { z };
    Some(Fact { t0, t1, t2, c })
}

/// `f` with each unused term (`a == 0`) on `L(0)` and after the used ones, so facts that differ only there are one fact;
/// `comb_x` accepts it from
/// `f` (`1*f`: an unused term's variable carries no coefficient, and the order of terms is no part of a fact).
fn zpad(f: Fact) -> (r: Fact)
    ensures fact_wf(f) ==> fact_wf(r),
{
    let z = Term { v: Var::L(0), a: 0 };
    // used terms first, in order: facts that differ only in where their unused terms sit are one fact
    let (a, b, c) = (if f.t0.a == 0 { z } else { f.t0 }, if f.t1.a == 0 { z } else { f.t1 }, if f.t2.a == 0 { z } else { f.t2 });
    let (a, b) = if a.a == 0 { (b, z) } else { (a, b) };
    let (b, c) = if b.a == 0 { (c, z) } else { (b, c) };
    let (a, b) = if a.a == 0 { (b, z) } else { (a, b) };
    Fact { t0: a, t1: b, t2: c, c: f.c }
}

/// The facts `r` (a successor's, `rel_win::rel_succ`) closed by one Fourier-Motzkin round (§15.3): each pair that shares
/// a variable with opposite signs adds the combination that eliminates it, as `rel_x::comb_x` finds it, so
/// `check_cert`'s successor test accepts every fact (none if `r` has more than `got_x` reads). Semi-naive (NUM-A): a
/// fact of `old` (the state before) was closed at its own step, so only pairs with a new fact are combined, and the
/// facts kept are the new ones, then their combinations, then the old ones, up to `REL_CAP`; a one-term fact the
/// successor's window `g` implies is not kept (`rel_win` gives it back). Kept within `rel_x::rel_wf_x`'s bounds:
/// well-formed facts (unused terms normalised, `zpad`), at most `REL_CAP`, at most 64 congruences with `t <= 6`.
pub fn close_x(r: &NumRel, old: &NumRel, g: &Vec<AbsVal>) -> (c: NumRel) {
    let mut base: Vec<Fact> = Vec::new();
    let mut nw: Vec<bool> = Vec::new();
    if r.facts.len() <= 128 {
        let mut i = 0;
        while i < r.facts.len()
            invariant forall|q: int| 0 <= q < base@.len() ==> fact_wf(#[trigger] base@[q]), base@.len() == nw@.len(),
            decreases r.facts.len() - i,
        {
            let f = zpad(r.facts[i]);
            if base.len() < 128 && fact_wf_x(f) && !has_fact(&base, f) { base.push(f); nw.push(!has_fact(&old.facts, f)); }
            i += 1;
        }
    }
    let n = base.len();
    let mut facts: Vec<Fact> = Vec::new();
    let mut i = 0;
    while i < n
        invariant n == base@.len(), n == nw@.len(), i <= n,
        decreases n - i,
    {
        if nw[i] && facts.len() < REL_CAP && !win_implied(base[i], g) { facts.push(base[i]); }
        i += 1;
    }
    let mut i = 0;
    while i < n
        invariant n == base@.len(), n == nw@.len(), forall|q: int| 0 <= q < base@.len() ==> fact_wf(#[trigger] base@[q]),
        decreases n - i,
    {
        let mut j = i + 1;
        while j < n
            invariant n == base@.len(), n == nw@.len(), i < n, forall|q: int| 0 <= q < base@.len() ==> fact_wf(#[trigger] base@[q]),
            decreases n - j,
        {
            if nw[i] || nw[j] {
                let (f1, f2) = (base[i], base[j]);
                let mut p = 0;
                while p < 9 && facts.len() < REL_CAP
                    invariant fact_wf(f1), fact_wf(f2),
                    decreases 9 - p,
                {
                    let x = term_at(f1, p / 3);
                    let y = term_at(f2, p % 3);
                    if eq_var(x.v, y.v) && ((x.a > 0 && y.a < 0) || (x.a < 0 && y.a > 0)) {
                        let ax: u64 = if x.a > 0 { x.a as u64 } else { (-x.a) as u64 };
                        let ay: u64 = if y.a > 0 { y.a as u64 } else { (-y.a) as u64 };
                        let d = gcd_u(ax, ay);
                        assert(ay / d <= ay && ax / d <= ax) by (nonlinear_arith) requires d >= 1;
                        if let Some(g2) = comb_fact(f1, f2, (ay / d) as i64, (ax / d) as i64) {
                            if !has_fact(&facts, g2) && !win_implied(g2, g) && comb_x(f1, f2, g2).is_some() { facts.push(g2); }
                        }
                    }
                    p += 1;
                }
            }
            j += 1;
        }
        i += 1;
    }
    let mut i = 0;
    while i < n
        invariant n == base@.len(), n == nw@.len(), i <= n,
        decreases n - i,
    {
        if !nw[i] && facts.len() < REL_CAP && !win_implied(base[i], g) && !has_fact(&facts, base[i]) { facts.push(base[i]); }
        i += 1;
    }
    let mut cong: Vec<Cong> = Vec::new();
    let mut i = 0;
    while i < r.cong.len()
        decreases r.cong.len() - i,
    {
        let x = r.cong[i];
        if cong.len() < 64 && x.t <= 6 && x.r < p2_x(x.t) { cong.push(x); }
        i += 1;
    }
    NumRel { facts, cong }
}

/// `f` is one term `a*G(r) + c <= 0` that `r`'s window in `g` already implies (`rel_win` gives it back at each step,
/// so a certificate state need not keep it).
fn win_implied(f: Fact, g: &Vec<AbsVal>) -> bool {
    let n = (f.t0.a != 0) as u8 + (f.t1.a != 0) as u8 + (f.t2.a != 0) as u8;
    if n != 1 || g.len() != 16 { return false; }
    let t = if f.t0.a != 0 { f.t0 } else if f.t1.a != 0 { f.t1 } else { f.t2 };
    let r = match t.v { Var::G(r) => r, _ => return false };
    let v = g[crate::infer_call::gx(r)];
    if !(matches!(v.kind, Kind::Num) || matches!(v.kind, Kind::Ptr(Region::Stack)) || matches!(v.kind, Kind::Ptr(Region::Image))
        || matches!(v.kind, Kind::Ptr(Region::View(_)))) { return false; }
    let (lo, hi) = (v.range.lo, v.range.hi);
    if lo < -0x2_0000_0000_0000_0000i128 || hi > 0x2_0000_0000_0000_0000i128 || lo > hi { return false; }
    let x = if t.a > 0 { hi } else { lo };
    // |a| <= 2^16 (fact_wf in close_x's facts), |x| <= 2^65, |c| < 2^70: no overflow
    if t.a < -0x1_0000 || t.a > 0x1_0000 || f.c <= -0x40_0000_0000_0000_0000i128 || f.c >= 0x40_0000_0000_0000_0000i128 { return false; }
    (t.a as i128) * x + f.c <= 0
}

/// `v` with a number's window `hi - lo >= 2^64` wide (a join or a widening can make one, NUM-W's R-W5) as the
/// unsigned range, which `taint_ops::le_val` puts above any number; a narrower one, or another kind, unchanged.
fn wide_val(v: AbsVal) -> (r: AbsVal) {
    let (lo, hi) = (v.range.lo, v.range.hi);
    if matches!(v.kind, Kind::Num) && lo <= 0x7fff_fffe_ffff_ffff_ffff_ffff_ffff_ffffi128 && hi >= lo + 0x1_0000_0000_0000_0000i128 {
        AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffffi128, lt: None } }
    } else {
        v
    }
}

/// `s` with every register and slot window `wide_val` re-normalised.
pub fn wide_x(s: AbsState) -> (r: AbsState) {
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut k = 0;
    while k < s.gpr.len()
        decreases s.gpr.len() - k,
    {
        gpr.push(wide_val(s.gpr[k]));
        k += 1;
    }
    let mut stk: Vec<(i128, AbsVal)> = Vec::new();
    let mut k = 0;
    while k < s.stk.len()
        decreases s.stk.len() - k,
    {
        stk.push((s.stk[k].0, wide_val(s.stk[k].1)));
        k += 1;
    }
    AbsState { gpr, flags: s.flags, xmm: s.xmm, mem: s.mem, stk, cmp: s.cmp, depth: s.depth, lens: s.lens, rel: s.rel }
}

} // verus!
