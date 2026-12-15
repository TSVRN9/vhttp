//! CT-ASM NUM (docs/design/ct-asm.md §15.3): the order and the join on `AbsState.rel`.
//! - `rel_le(a, b)` (in `le`, infer's order): each fact of `b` is one of `a`'s, each congruence of `b` follows from one
//!   of `a`'s, and every variable they use means the same in both states (`compat`, R-A1).
//! - `rel_le_cert(a, b)` (in `le_cert`, `check_cert`'s successor test): each fact of `b` is one combination
//!   `l1*f1 + l2*f2` (`l1, l2 >= 0`) of two facts of `a` with a constant no tighter, which covers a fact of `a` itself
//!   (`l2 == 0`) in any term order. The combination is checked as "every variable's coefficients cancel" (`zsum`),
//!   so it needs no normal form.
//! - `rel_meet` (`join` and `widen`, infer only): the facts in both whose variables keep their meaning in the joined
//!   state, and for each variable congruent on both sides the largest common modulus.
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- one combination of two facts ----

/// `g`'s terms scaled by `l`.
pub open spec fn scale(g: Fact, l: int) -> Seq<(Var, int)> {
    seq![(g.t0.v, l * g.t0.a), (g.t1.v, l * g.t1.a), (g.t2.v, l * g.t2.a)]
}

/// The sum of the coefficients on `v`.
pub open spec fn csum(ts: Seq<(Var, int)>, v: Var) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { csum(ts.drop_last(), v) + if ts.last().0 == v { ts.last().1 } else { 0 } }
}

/// Every variable's coefficients cancel.
pub open spec fn zsum(ts: Seq<(Var, int)>) -> bool { forall|i: int| 0 <= i < ts.len() ==> csum(ts, #[trigger] ts[i].0) == 0 }

/// `l1*f1 + l2*f2 - g` has no variable left.
pub open spec fn comb_terms(f1: Fact, f2: Fact, g: Fact, l1: int, l2: int) -> Seq<(Var, int)> {
    scale(f1, l1) + scale(f2, l2) + scale(g, -1)
}

/// `g` follows from `f1` and `f2` by `l1*f1 + l2*f2`.
pub open spec fn comb_ok(f1: Fact, f2: Fact, g: Fact, l1: int, l2: int) -> bool {
    l1 >= 0 && l2 >= 0 && zsum(comb_terms(f1, f2, g, l1, l2)) && g.c <= l1 * f1.c + l2 * f2.c
}

// ---- the order ----

/// A fact of `b` that is one of `a`'s, with its variables meaning the same.
pub open spec fn fact_in(a: AbsSt, b: AbsSt, g: Fact) -> bool {
    fact_compat(a.gpr, a.stk, b.gpr, b.stk, g) && a.rel.facts.contains(g)
}

/// A fact of `b` that one combination of two facts of `r` gives, with its variables meaning in `b` what they mean in
/// `a`.
pub open spec fn got(a: AbsSt, r: NumRelS, b: AbsSt, g: Fact) -> bool {
    &&& fact_compat(a.gpr, a.stk, b.gpr, b.stk, g)
    &&& exists|i1: int, i2: int, l1: int, l2: int| 0 <= i1 < r.facts.len() && 0 <= i2 < r.facts.len()
        && #[trigger] comb_ok(r.facts[i1], r.facts[i2], g, l1, l2)
}

/// `x` gives `y`: the same variable, a modulus `2^y.t` dividing `2^x.t` (at most 64), and `y.r` its remainder.
pub open spec fn cong_le(x: Cong, y: Cong) -> bool {
    x.v == y.v && y.t <= x.t && x.t <= 6 && (x.r as int) % (pow2(y.t as nat) as int) == y.r as int
}

/// A congruence of `b` that one of `r`'s gives, with its variable meaning in `b` what it means in `a`.
pub open spec fn cong_got(a: AbsSt, r: NumRelS, b: AbsSt, c: Cong) -> bool {
    compat(a.gpr, a.stk, b.gpr, b.stk, c.v) && exists|i: int| 0 <= i < r.cong.len() && #[trigger] cong_le(r.cong[i], c)
}

/// Infer's order on `rel` (syntactic).
pub open spec fn rel_le(a: AbsSt, b: AbsSt) -> bool {
    &&& forall|j: int| 0 <= j < b.rel.facts.len() ==> #[trigger] fact_in(a, b, b.rel.facts[j])
    &&& forall|j: int| 0 <= j < b.rel.cong.len() ==> #[trigger] cong_got(a, a.rel, b, b.rel.cong[j])
}

/// The certificate's order on `rel`, for `a` with the facts `r`: a fact may also be one combination of two (§15.3).
pub open spec fn rel_le_cert(a: AbsSt, r: NumRelS, b: AbsSt) -> bool {
    &&& forall|j: int| 0 <= j < b.rel.facts.len() ==> #[trigger] got(a, r, b, b.rel.facts[j])
    &&& forall|j: int| 0 <= j < b.rel.cong.len() ==> #[trigger] cong_got(a, r, b, b.rel.cong[j])
}

// ---- the join ----

/// The last congruence on `v`.
pub open spec fn cong_at(cs: Seq<Cong>, v: Var) -> Option<Cong>
    decreases cs.len(),
{
    if cs.len() == 0 { None } else if cs.last().v == v { Some(cs.last()) } else { cong_at(cs.drop_last(), v) }
}

/// The largest `t' <= t` with `r1 ≡ r2 (mod 2^t')`.
pub open spec fn cj(r1: int, r2: int, t: nat) -> nat
    decreases t,
{
    if t == 0 || r1 % (pow2(t) as int) == r2 % (pow2(t) as int) { t } else { cj(r1, r2, (t - 1) as nat) }
}

/// The congruence both `x` and `y` give.
pub open spec fn cong_join(x: Cong, y: Cong) -> Cong {
    let t = cj(x.r as int, y.r as int, if x.t <= y.t { x.t as nat } else { y.t as nat });
    Cong { v: x.v, t: t as u8, r: (x.r as int % (pow2(t) as int)) as u8 }
}

/// `a`'s fact `x` stays in the join (registers `g`, slots `stk`): `b` has it and its variables keep their meaning.
pub open spec fn keep_fact(a: AbsSt, b: AbsSt, g: Seq<AbsVal>, stk: Seq<(i128, AbsVal)>, x: Fact) -> bool {
    a.rel.facts.contains(x) && b.rel.facts.contains(x) && fact_compat(a.gpr, a.stk, g, stk, x) && fact_compat(b.gpr, b.stk, g, stk, x)
}

/// `a`'s congruence `x` gives one in the join: `b` has one on its variable, both moduli at most 64, a common
/// modulus above 1, and the variable keeps its meaning.
pub open spec fn keep_cong(a: AbsSt, b: AbsSt, g: Seq<AbsVal>, stk: Seq<(i128, AbsVal)>, x: Cong) -> bool {
    &&& a.rel.cong.contains(x) && cong_at(b.rel.cong, x.v) is Some
    &&& x.t <= 6 && cong_at(b.rel.cong, x.v)->Some_0.t <= 6 && cong_join(x, cong_at(b.rel.cong, x.v)->Some_0).t > 0
    &&& compat(a.gpr, a.stk, g, stk, x.v) && compat(b.gpr, b.stk, g, stk, x.v)
}

/// The join's `rel`, for the joined registers `g` and slots `stk`.
pub open spec fn rel_meet(a: AbsSt, b: AbsSt, g: Seq<AbsVal>, stk: Seq<(i128, AbsVal)>) -> NumRelS {
    NumRelS {
        facts: a.rel.facts.filter(|x: Fact| keep_fact(a, b, g, stk, x)),
        cong: a.rel.cong.filter(|x: Cong| keep_cong(a, b, g, stk, x)).map_values(|x: Cong| cong_join(x, cong_at(b.rel.cong, x.v)->Some_0)),
    }
}

} // verus!
