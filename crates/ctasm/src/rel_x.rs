//! CT-ASM NUM (docs/design/ct-asm.md §15.3): the exec side of `rel_ops`. `rel_le_x` decides infer's order on `rel`,
//! `rel_le_cert_x` the certificate's (sound, not complete: it tries, for each pair of facts, the combination `1*f1`
//! and the ones that cancel a variable the two share, with the gcd-reduced multipliers), `rel_meet_x` computes the
//! join, and `rel_wf_x` is the checker's bound on a certificate state's facts (64 facts and 64 congruences, `|a_i| <=
//! 2^16`, `|c| < 2^70`, `t <= 6`), stricter than `ok_at` (ruling COORD-CT6).
use crate::elf::Image;
use crate::infer_call::gx;
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_ops::*;
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
use crate::taint_ops::{eq_gpr, eq_kind, slot_at_x};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

verus! {

pub fn eq_var(x: Var, y: Var) -> (r: bool)
    ensures r == (x == y),
{
    match (x, y) {
        (Var::G(a), Var::G(b)) => eq_gpr(a, b),
        (Var::S(a), Var::S(b)) => a == b,
        (Var::L(a), Var::L(b)) => a == b,
        _ => false,
    }
}

pub fn eq_term(x: Term, y: Term) -> (r: bool)
    ensures r == (x == y),
{
    eq_var(x.v, y.v) && x.a == y.a
}

pub fn eq_fact(x: Fact, y: Fact) -> (r: bool)
    ensures r == (x == y),
{
    eq_term(x.t0, y.t0) && eq_term(x.t1, y.t1) && eq_term(x.t2, y.t2) && x.c == y.c
}

pub fn rep_top_x() -> (r: AbsVal)
    ensures r == rep_top(),
{
    AbsVal { sec: 0xff, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None } }
}

pub fn var_av_x(g: &Vec<AbsVal>, stk: &Vec<(i128, AbsVal)>, v: Var) -> (r: AbsVal)
    requires g@.len() == 16,
    ensures r == var_av(g@, stk@, v),
{
    match v {
        Var::G(x) => g[gx(x)],
        Var::S(o) => match slot_at_x(stk, o) { Some(w) => w, None => rep_top_x() },
        Var::L(_) => rep_top_x(),
    }
}

/// `h < l + 2^64` without overflow.
fn below_x(h: i128, l: i128) -> (r: bool)
    ensures r == (h < l + two64()),
{
    if l > i128::MAX - 0x1_0000_0000_0000_0000i128 { true } else { h < l + 0x1_0000_0000_0000_0000i128 }
}

/// `len_num`.
pub fn len_num_x(x: AbsVal, y: AbsVal) -> (r: bool)
    ensures r == len_num(x, y),
{
    match (x.kind, y.kind) {
        (Kind::Ptr(Region::Len(_)), Kind::Num) => 0 <= x.range.lo && x.range.hi < 0x8000_0000_0000_0000 && y.range.lo == 0
            && y.range.hi < 0x1_0000_0000_0000_0000,
        _ => false,
    }
}

pub fn win_le_x(x: AbsVal, y: AbsVal) -> (r: bool)
    ensures r == win_le(x, y),
{
    if !eq_kind(x.kind, y.kind) {
        return len_num_x(x, y);
    }
    match x.kind {
        Kind::Num | Kind::Ptr(_) => y.range.lo <= x.range.lo && below_x(x.range.hi, y.range.lo) && below_x(y.range.hi, y.range.lo),
        _ => true,
    }
}

pub fn compat_x(ga: &Vec<AbsVal>, sa: &Vec<(i128, AbsVal)>, gb: &Vec<AbsVal>, sb: &Vec<(i128, AbsVal)>, v: Var) -> (r: bool)
    requires ga@.len() == 16, gb@.len() == 16,
    ensures r == compat(ga@, sa@, gb@, sb@, v),
{
    win_le_x(var_av_x(ga, sa, v), var_av_x(gb, sb, v))
}

pub fn fact_compat_x(ga: &Vec<AbsVal>, sa: &Vec<(i128, AbsVal)>, gb: &Vec<AbsVal>, sb: &Vec<(i128, AbsVal)>, g: Fact) -> (r: bool)
    requires ga@.len() == 16, gb@.len() == 16,
    ensures r == fact_compat(ga@, sa@, gb@, sb@, g),
{
    (g.t0.a == 0 || compat_x(ga, sa, gb, sb, g.t0.v)) && (g.t1.a == 0 || compat_x(ga, sa, gb, sb, g.t1.v))
        && (g.t2.a == 0 || compat_x(ga, sa, gb, sb, g.t2.v))
}

pub fn has_fact(fs: &Vec<Fact>, x: Fact) -> (r: bool)
    ensures r == fs@.contains(x),
{
    let mut i = 0;
    while i < fs.len()
        invariant i <= fs@.len(), forall|k: int| 0 <= k < i ==> fs@[k] != x,
        decreases fs.len() - i,
    {
        if eq_fact(fs[i], x) {
            assert(fs@[i as int] == x);
            return true;
        }
        i += 1;
    }
    false
}

/// `2^t`.
pub fn p2_x(t: u8) -> (r: u8)
    requires t <= 6,
    ensures r as int == pow2(t as nat), 0 < r <= 64,
{
    proof { lemma2_to64(); }
    match t { 0 => 1, 1 => 2, 2 => 4, 3 => 8, 4 => 16, 5 => 32, _ => 64 }
}

pub fn cong_le_x(x: Cong, y: Cong) -> (r: bool)
    ensures r == cong_le(x, y),
{
    eq_var(x.v, y.v) && y.t <= x.t && x.t <= 6 && x.r % p2_x(y.t) == y.r
}

pub fn cong_got_x(a: &AbsState, r: &NumRel, b: &AbsState, c: Cong) -> (res: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures res == cong_got(a@, r@, b@, c),
{
    if !compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, c.v) {
        return false;
    }
    let mut i = 0;
    while i < r.cong.len()
        invariant i <= r.cong@.len(), forall|k: int| 0 <= k < i ==> !cong_le(r.cong@[k], c),
            compat(a@.gpr, a@.stk, b@.gpr, b@.stk, c.v),
        decreases r.cong.len() - i,
    {
        if cong_le_x(r.cong[i], c) {
            assert(cong_le(r@.cong[i as int], c));
            assert(compat(a@.gpr, a@.stk, b@.gpr, b@.stk, c.v));
            return true;
        }
        i += 1;
    }
    false
}

/// `rel_le(a, b)`.
pub fn rel_le_x(a: &AbsState, b: &AbsState) -> (r: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == rel_le(a@, b@),
{
    let mut j = 0;
    while j < b.rel.facts.len()
        invariant j <= b.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16,
            forall|k: int| 0 <= k < j ==> #[trigger] fact_in(a@, b@, b@.rel.facts[k]),
        decreases b.rel.facts.len() - j,
    {
        let g = b.rel.facts[j];
        if !(fact_compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, g) && has_fact(&a.rel.facts, g)) {
            assert(!fact_in(a@, b@, b@.rel.facts[j as int]));
            return false;
        }
        j += 1;
    }
    let mut j = 0;
    while j < b.rel.cong.len()
        invariant j <= b.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16,
            forall|k: int| 0 <= k < j ==> #[trigger] cong_got(a@, a@.rel, b@, b@.rel.cong[k]),
        decreases b.rel.cong.len() - j,
    {
        if !cong_got_x(a, &a.rel, b, b.rel.cong[j]) {
            assert(!cong_got(a@, a@.rel, b@, b@.rel.cong[j as int]));
            return false;
        }
        j += 1;
    }
    true
}

// ---- one combination ----

pub open spec fn small(a: i64) -> bool { -0x1_0000 <= a <= 0x1_0000 }

/// The checker's bound on a fact.
pub open spec fn fact_wf(g: Fact) -> bool {
    small(g.t0.a) && small(g.t1.a) && small(g.t2.a) && -0x40_0000_0000_0000_0000 < g.c < 0x40_0000_0000_0000_0000
}

pub fn fact_wf_x(g: Fact) -> (r: bool)
    ensures r == fact_wf(g),
{
    -0x1_0000 <= g.t0.a && g.t0.a <= 0x1_0000 && -0x1_0000 <= g.t1.a && g.t1.a <= 0x1_0000 && -0x1_0000 <= g.t2.a
        && g.t2.a <= 0x1_0000 && -0x40_0000_0000_0000_0000i128 < g.c && g.c < 0x40_0000_0000_0000_0000i128
}

/// The coefficients as integers.
pub open spec fn ints(ts: Seq<(Var, i64)>) -> Seq<(Var, int)> { ts.map_values(|p: (Var, i64)| (p.0, p.1 as int)) }

/// `zsum` of at most 9 terms of at most `2^33` each.
fn zsum_x(ts: &Vec<(Var, i64)>) -> (r: bool)
    requires ts@.len() <= 9, forall|k: int| 0 <= k < ts@.len() ==> -0x2_0000_0000 <= #[trigger] ts@[k].1 <= 0x2_0000_0000,
    ensures r ==> zsum(ints(ts@)),
{
    let ghost s = ints(ts@);
    let mut i = 0;
    while i < ts.len()
        invariant i <= ts@.len(), s == ints(ts@), ts@.len() <= 9,
            forall|k: int| 0 <= k < ts@.len() ==> -0x2_0000_0000 <= #[trigger] ts@[k].1 <= 0x2_0000_0000,
            forall|k: int| 0 <= k < i ==> csum(s, #[trigger] s[k].0) == 0,
        decreases ts.len() - i,
    {
        let v = ts[i].0;
        let mut acc: i128 = 0;
        let mut j = 0;
        while j < ts.len()
            invariant j <= ts@.len(), i < ts@.len(), s == ints(ts@), ts@.len() <= 9, v == ts@[i as int].0,
                forall|k: int| 0 <= k < ts@.len() ==> -0x2_0000_0000 <= #[trigger] ts@[k].1 <= 0x2_0000_0000,
                acc as int == csum(s.take(j as int), v), -(j as int) * 0x2_0000_0000 <= acc <= (j as int) * 0x2_0000_0000,
            decreases ts.len() - j,
        {
            if eq_var(ts[j].0, v) {
                acc = acc + ts[j].1 as i128;
            }
            proof {
                assert(s.take(j as int + 1).drop_last() =~= s.take(j as int));
                assert(s.take(j as int + 1).last() == s[j as int]);
            }
            j += 1;
        }
        proof { assert(s.take(ts@.len() as int) =~= s); }
        if acc != 0 {
            return false;
        }
        i += 1;
    }
    true
}

proof fn lemma_mul16(l: i64, a: i64)
    requires 0 <= l <= 0x1_0000, small(a),
    ensures -0x1_0000_0000 <= l * a <= 0x1_0000_0000,
{
    assert(-0x1_0000_0000 <= l * a <= 0x1_0000_0000) by (nonlinear_arith) requires 0 <= l <= 0x1_0000, -0x1_0000 <= a <= 0x1_0000;
}

proof fn lemma_mul70(l: i64, c: i128)
    requires 0 <= l <= 0x1_0000, -0x40_0000_0000_0000_0000 < c < 0x40_0000_0000_0000_0000,
    ensures -0x100_0000_0000_0000_0000_0000 <= l * c <= 0x100_0000_0000_0000_0000_0000,
{
    assert(-0x100_0000_0000_0000_0000_0000 <= l * c <= 0x100_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires 0 <= l <= 0x1_0000, -0x40_0000_0000_0000_0000 < c < 0x40_0000_0000_0000_0000;
}

/// `l1*f1 + l2*f2` gives `g`.
fn comb_check(f1: Fact, f2: Fact, g: Fact, l1: i64, l2: i64) -> (r: bool)
    requires fact_wf(f1), fact_wf(f2), fact_wf(g), 0 <= l1 <= 0x1_0000, 0 <= l2 <= 0x1_0000,
    ensures r ==> comb_ok(f1, f2, g, l1 as int, l2 as int),
{
    proof {
        lemma_mul16(l1, f1.t0.a); lemma_mul16(l1, f1.t1.a); lemma_mul16(l1, f1.t2.a);
        lemma_mul16(l2, f2.t0.a); lemma_mul16(l2, f2.t1.a); lemma_mul16(l2, f2.t2.a);
        lemma_mul70(l1, f1.c); lemma_mul70(l2, f2.c);
    }
    let mut ts: Vec<(Var, i64)> = Vec::new();
    ts.push((f1.t0.v, l1 * f1.t0.a));
    ts.push((f1.t1.v, l1 * f1.t1.a));
    ts.push((f1.t2.v, l1 * f1.t2.a));
    ts.push((f2.t0.v, l2 * f2.t0.a));
    ts.push((f2.t1.v, l2 * f2.t1.a));
    ts.push((f2.t2.v, l2 * f2.t2.a));
    ts.push((g.t0.v, -g.t0.a));
    ts.push((g.t1.v, -g.t1.a));
    ts.push((g.t2.v, -g.t2.a));
    proof {
        assert(ints(ts@) =~= comb_terms(f1, f2, g, l1 as int, l2 as int));
    }
    zsum_x(&ts) && g.c <= l1 as i128 * f1.c + l2 as i128 * f2.c
}

fn gcd_x(x: u64, y: u64) -> (r: u64)
    requires x >= 1,
    ensures r >= 1,
{
    let mut a = x;
    let mut b = y;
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

fn term_x(f: Fact, p: usize) -> (t: Term)
    ensures small(f.t0.a) && small(f.t1.a) && small(f.t2.a) ==> small(t.a),
{
    if p == 0 { f.t0 } else if p == 1 { f.t1 } else { f.t2 }
}

/// Multipliers `(l1, l2)` with `l1*f1 + l2*f2` giving `g`: `f1` alone, or the two that cancel a variable `f1` and `f2`
/// share with opposite signs (reduced by their gcd).
pub fn comb_x(f1: Fact, f2: Fact, g: Fact) -> (r: Option<(i64, i64)>)
    ensures r matches Some((l1, l2)) ==> comb_ok(f1, f2, g, l1 as int, l2 as int),
{
    if !(fact_wf_x(f1) && fact_wf_x(f2) && fact_wf_x(g)) {
        return None;
    }
    if comb_check(f1, f2, g, 1, 0) {
        return Some((1, 0));
    }
    let mut p = 0;
    while p < 3
        invariant fact_wf(f1), fact_wf(f2), fact_wf(g),
        decreases 3 - p,
    {
        let mut q = 0;
        while q < 3
            invariant fact_wf(f1), fact_wf(f2), fact_wf(g),
            decreases 3 - q,
        {
            let x = term_x(f1, p);
            let y = term_x(f2, q);
            if eq_var(x.v, y.v) && ((x.a > 0 && y.a < 0) || (x.a < 0 && y.a > 0)) {
                let ax: u64 = if x.a > 0 { x.a as u64 } else { (-x.a) as u64 };
                let ay: u64 = if y.a > 0 { y.a as u64 } else { (-y.a) as u64 };
                let d = gcd_x(ax, ay);
                assert(ay / d <= ay && ax / d <= ax) by (nonlinear_arith) requires d >= 1;
                let l1 = (ay / d) as i64;
                let l2 = (ax / d) as i64;
                if comb_check(f1, f2, g, l1, l2) {
                    return Some((l1, l2));
                }
            }
            q += 1;
        }
        p += 1;
    }
    None
}

/// `got(a, r, b, g)`, tried over at most 64 facts of `r`.
pub fn got_x(a: &AbsState, r: &NumRel, b: &AbsState, g: Fact) -> (res: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures res ==> got(a@, r@, b@, g),
{
    if !fact_compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, g) {
        return false;
    }
    let n = r.facts.len();
    if n > 64 {
        return false;
    }
    // one fact alone first: most facts an entry keeps are the successor's own
    let mut i = 0;
    while i < n
        invariant i <= n, n == r.facts@.len(), fact_compat(a@.gpr, a@.stk, b@.gpr, b@.stk, g),
        decreases n - i,
    {
        if let Some((l1, l2)) = comb_x(r.facts[i], r.facts[i], g) {
            assert(comb_ok(r@.facts[i as int], r@.facts[i as int], g, l1 as int, l2 as int));
            return true;
        }
        i += 1;
    }
    let mut i1 = 0;
    while i1 < n
        invariant i1 <= n, n == r.facts@.len(), fact_compat(a@.gpr, a@.stk, b@.gpr, b@.stk, g),
        decreases n - i1,
    {
        let mut i2 = 0;
        while i2 < n
            invariant i2 <= n, i1 < n, n == r.facts@.len(), fact_compat(a@.gpr, a@.stk, b@.gpr, b@.stk, g),
            decreases n - i2,
        {
            if let Some((l1, l2)) = comb_x(r.facts[i1], r.facts[i2], g) {
                assert(comb_ok(r@.facts[i1 as int], r@.facts[i2 as int], g, l1 as int, l2 as int));
                assert(fact_compat(a@.gpr, a@.stk, b@.gpr, b@.stk, g));
                return true;
            }
            i2 += 1;
        }
        i1 += 1;
    }
    false
}

/// `rel_le_cert(a, r, b)` (sound).
pub fn rel_le_cert_x(a: &AbsState, r: &NumRel, b: &AbsState) -> (res: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures res ==> rel_le_cert(a@, r@, b@),
{
    let mut j = 0;
    while j < b.rel.facts.len()
        invariant j <= b.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16,
            forall|k: int| 0 <= k < j ==> #[trigger] got(a@, r@, b@, b@.rel.facts[k]),
        decreases b.rel.facts.len() - j,
    {
        if !got_x(a, r, b, b.rel.facts[j]) {
            return false;
        }
        j += 1;
    }
    let mut j = 0;
    while j < b.rel.cong.len()
        invariant j <= b.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16,
            forall|k: int| 0 <= k < j ==> #[trigger] cong_got(a@, r@, b@, b@.rel.cong[k]),
        decreases b.rel.cong.len() - j,
    {
        if !cong_got_x(a, r, b, b.rel.cong[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// The checker's bound on a certificate state's facts (no spec: `ok_at_x` may only be stricter than `ok_at`).
pub fn rel_wf_x(r: &NumRel) -> (res: bool) {
    if r.facts.len() > 64 || r.cong.len() > 64 {
        return false;
    }
    let mut i = 0;
    while i < r.facts.len()
        decreases r.facts.len() - i,
    {
        if !fact_wf_x(r.facts[i]) {
            return false;
        }
        i += 1;
    }
    let mut i = 0;
    while i < r.cong.len()
        decreases r.cong.len() - i,
    {
        let c = r.cong[i];
        if c.t > 6 || c.r >= p2_x(c.t) {
            return false;
        }
        i += 1;
    }
    true
}

// ---- the join ----

pub fn cong_at_x(cs: &Vec<Cong>, v: Var) -> (r: Option<Cong>)
    ensures r == cong_at(cs@, v),
{
    let mut i = cs.len();
    proof { assert(cs@.take(i as int) =~= cs@); }
    while i > 0
        invariant i <= cs@.len(), cong_at(cs@, v) == cong_at(cs@.take(i as int), v),
        decreases i,
    {
        proof { assert(cs@.take(i as int).drop_last() =~= cs@.take(i as int - 1)); }
        if eq_var(cs[i - 1].v, v) {
            return Some(cs[i - 1]);
        }
        i -= 1;
    }
    None
}

fn same_mod(x: u8, y: u8, t: u8) -> (r: bool)
    requires t <= 6,
    ensures r == (x as int % (pow2(t as nat) as int) == y as int % (pow2(t as nat) as int)),
{
    let m = p2_x(t);
    x % m == y % m
}

pub fn cong_join_x(x: Cong, y: Cong) -> (r: Cong)
    requires x.t <= 6, y.t <= 6,
    ensures r == cong_join(x, y),
{
    let ghost t0: nat = if x.t <= y.t { x.t as nat } else { y.t as nat };
    let mut t = if x.t <= y.t { x.t } else { y.t };
    while t > 0 && !same_mod(x.r, y.r, t)
        invariant t <= 6, cj(x.r as int, y.r as int, t0) == cj(x.r as int, y.r as int, t as nat),
        decreases t,
    {
        t -= 1;
    }
    let m = p2_x(t);
    Cong { v: x.v, t, r: x.r % m }
}

/// `rel_meet(a, b, g, stk)`.
pub fn rel_meet_x(a: &AbsState, b: &AbsState, g: &Vec<AbsVal>, stk: &Vec<(i128, AbsVal)>) -> (r: NumRel)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16, g@.len() == 16,
    ensures r@ == rel_meet(a@, b@, g@, stk@),
{
    let mut facts: Vec<Fact> = Vec::new();
    let mut i = 0;
    while i < a.rel.facts.len()
        invariant
            i <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, g@.len() == 16,
            facts@ == a@.rel.facts.take(i as int).filter(|x: Fact| keep_fact(a@, b@, g@, stk@, x)),
        decreases a.rel.facts.len() - i,
    {
        let x = a.rel.facts[i];
        proof { assert(a@.rel.facts[i as int] == x); assert(a@.rel.facts.contains(x)); }
        if has_fact(&b.rel.facts, x) && fact_compat_x(&a.gpr, &a.stk, g, stk, x) && fact_compat_x(&b.gpr, &b.stk, g, stk, x) {
            facts.push(x);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.facts.take(i as int + 1).drop_last() =~= a@.rel.facts.take(i as int));
            assert(a@.rel.facts.take(i as int + 1).last() == x);
        }
        i += 1;
    }
    proof { assert(a@.rel.facts.take(a.rel.facts@.len() as int) =~= a@.rel.facts); }
    let mut cong: Vec<Cong> = Vec::new();
    let mut i = 0;
    while i < a.rel.cong.len()
        invariant
            i <= a.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, g@.len() == 16,
            cong@ == a@.rel.cong.take(i as int).filter(|x: Cong| keep_cong(a@, b@, g@, stk@, x)).map_values(
                |x: Cong| cong_join(x, cong_at(b@.rel.cong, x.v)->Some_0)),
        decreases a.rel.cong.len() - i,
    {
        let x = a.rel.cong[i];
        proof { assert(a@.rel.cong[i as int] == x); assert(a@.rel.cong.contains(x)); }
        let ghost before = a@.rel.cong.take(i as int).filter(|x: Cong| keep_cong(a@, b@, g@, stk@, x));
        let ghost mut keep = false;
        if let Some(y) = cong_at_x(&b.rel.cong, x.v) {
            if x.t <= 6 && y.t <= 6 {
                let jn = cong_join_x(x, y);
                if jn.t > 0 && compat_x(&a.gpr, &a.stk, g, stk, x.v) && compat_x(&b.gpr, &b.stk, g, stk, x.v) {
                    proof { assert(before.push(x).map_values(|x: Cong| cong_join(x, cong_at(b@.rel.cong, x.v)->Some_0))
                        =~= cong@.push(jn)); }
                    cong.push(jn);
                    proof { keep = true; }
                }
            }
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.cong.take(i as int + 1).drop_last() =~= a@.rel.cong.take(i as int));
            assert(a@.rel.cong.take(i as int + 1).last() == x);
            assert(keep == keep_cong(a@, b@, g@, stk@, x));
        }
        i += 1;
    }
    proof { assert(a@.rel.cong.take(a.rel.cong@.len() as int) =~= a@.rel.cong); }
    NumRel { facts, cong }
}

// ---- the successor's facts ----

/// `rel_post`.
#[allow(unused_variables)]
pub fn rel_post_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, j: usize, b: &AbsState) -> (r: NumRel)
    requires crate::taint_ops::wf(a@), crate::post_xm::ranges_ok(a@), pc + n <= u64::MAX,
    ensures r@ == rel_post(env(*img, *seed, depth as nat), i, pc, n as nat, a@, j as int, b@),
{
    if let Instr::Jcc { .. } | Instr::Cmov { .. } = i {
        return crate::rel_ref::rel_ref_x(i, pc, n, a, j, b);
    }
    if crate::rel_mem::mem_cls_x(i) { return crate::rel_mem::rel_post_mem_x(img, seed, depth, i, pc, n, a, b); }
    if crate::rel_alu::alu_cls_x(i) { return crate::rel_alu::rel_post_alu_x(i, a, b); }
    if crate::rel_keep::kcls_x(i) { return crate::rel_keep::rel_post_keep_x(img, seed, depth, i, pc, n, a, b); }
    let r = NumRel { facts: Vec::new(), cong: Vec::new() };
    proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
    r
}

} // verus!
