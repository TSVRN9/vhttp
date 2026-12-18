//! CT-ASM GDOM (docs/design/ct-asm.md §16.5, fill G1): L1 (linear forms add, scale and vanish), L2 (Farkas with
//! Chvátal-Gomory rounding, dead edges) and L3 (congruence combinations, j2), each proving its frozen `st_*`
//! (`gdom_sound`); `lemma_g1` gives all of them to the composition (`st_gdom`). Also the coefficient-sum facts the exec
//! checks (`gdom_check_x`) rest on: an accumulator whose per-variable sums (`ecsum`) are those of the combination.
use crate::gdom::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_adds, lemma_pow2_pos, pow2};

verus! {

// ---- multiples ----

/// `a` is `0` (`m == 0`) or a multiple of `m`.
pub open spec fn zm(a: int, m: int) -> bool { if m == 0 { a == 0 } else { a % m == 0 } }

/// Every variable's coefficients in `x` sum to a multiple of `m` (`m == 0`: to 0), named or not.
pub open spec fn zall(x: Seq<(EV, int)>, m: int) -> bool { forall|u: EV| zm(#[trigger] ecsum(x, u), m) }

pub proof fn lemma_zm0(m: int)
    requires m >= 0,
    ensures zm(0, m),
{
    if m > 0 { lemma_mod_multiples_basic(0, m); }
}

pub proof fn lemma_mod0_mul(a: int, b: int, m: int)
    requires m > 0, a % m == 0,
    ensures (a * b) % m == 0, (b * a) % m == 0,
{
    lemma_fundamental_div_mod(a, m);
    let k = a / m;
    assert(a * b == (k * b) * m && b * a == (k * b) * m) by (nonlinear_arith) requires a == m * k;
    lemma_mod_multiples_basic(k * b, m);
}

pub proof fn lemma_mod0_add(a: int, b: int, m: int)
    requires m > 0, a % m == 0, b % m == 0,
    ensures (a + b) % m == 0, (a - b) % m == 0,
{
    lemma_fundamental_div_mod(a, m);
    lemma_fundamental_div_mod(b, m);
    let (ka, kb) = (a / m, b / m);
    assert(a + b == (ka + kb) * m && a - b == (ka - kb) * m) by (nonlinear_arith) requires a == m * ka, b == m * kb;
    lemma_mod_multiples_basic(ka + kb, m);
    lemma_mod_multiples_basic(ka - kb, m);
}

pub proof fn lemma_zm_add(a: int, b: int, m: int)
    requires m >= 0, zm(a, m), zm(b, m),
    ensures zm(a + b, m),
{
    if m > 0 { lemma_mod0_add(a, b, m); }
}

/// A multiple of `m1·m2` is one of `m1`.
proof fn lemma_mod0_div(x: int, m1: int, m2: int)
    requires m1 > 0, m2 > 0, x % (m1 * m2) == 0,
    ensures x % m1 == 0,
{
    assert(m1 * m2 > 0) by (nonlinear_arith) requires m1 > 0, m2 > 0;
    lemma_fundamental_div_mod(x, m1 * m2);
    let k = x / (m1 * m2);
    assert(x == (m2 * k) * m1) by (nonlinear_arith) requires x == (m1 * m2) * k;
    lemma_mod_multiples_basic(m2 * k, m1);
}

/// A negative multiple of `m` is at most `-m`.
proof fn lemma_neg_mult(y: int, m: int)
    requires m > 0, y < 0, y % m == 0,
    ensures y <= -m,
{
    lemma_fundamental_div_mod(y, m);
    let k = y / m;
    assert(y <= -m) by (nonlinear_arith) requires y == m * k, y < 0, m > 0;
}

// ---- L1: linear forms ----

pub proof fn lemma_glin_cat_at<V>(n: spec_fn(V) -> int, x: Seq<(V, int)>, y: Seq<(V, int)>)
    ensures glin(n, x + y) == glin(n, x) + glin(n, y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        lemma_glin_cat_at(n, x, y.drop_last());
    }
}

pub proof fn lemma_glin_sc_at<V>(n: spec_fn(V) -> int, x: Seq<(V, int)>, l: int)
    ensures glin(n, sc(x, l)) == l * glin(n, x),
    decreases x.len(),
{
    if x.len() > 0 {
        assert(sc(x, l).drop_last() =~= sc(x.drop_last(), l));
        lemma_glin_sc_at(n, x.drop_last(), l);
        let (a, b, v) = (glin(n, x.drop_last()), x.last().1, n(x.last().0));
        assert(sc(x, l).last() == (x.last().0, l * b));
        assert(l * a + (l * b) * v == l * (a + b * v)) by (nonlinear_arith);
    }
}

/// `x` without `v`'s terms.
pub open spec fn rm(x: Seq<(EV, int)>, v: EV) -> Seq<(EV, int)>
    decreases x.len(),
{
    if x.len() == 0 {
        seq![]
    } else if x.last().0 == v {
        rm(x.drop_last(), v)
    } else {
        rm(x.drop_last(), v).push(x.last())
    }
}

proof fn lemma_rm(n: spec_fn(EV) -> int, x: Seq<(EV, int)>, v: EV)
    ensures
        glin(n, x) == ecsum(x, v) * n(v) + glin(n, rm(x, v)),
        rm(x, v).len() <= x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        let (y, w, b) = (x.drop_last(), x.last().0, x.last().1);
        lemma_rm(n, y, v);
        if w == v {
            let (e, nv) = (ecsum(y, v), n(v));
            assert(e * nv + b * nv == (e + b) * nv) by (nonlinear_arith);
        } else {
            assert(rm(x, v).drop_last() =~= rm(y, v));
        }
    }
}

proof fn lemma_ecsum_rm(x: Seq<(EV, int)>, v: EV, u: EV)
    ensures ecsum(rm(x, v), u) == if u == v { 0 } else { ecsum(x, u) },
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_ecsum_rm(x.drop_last(), v, u);
        if x.last().0 != v {
            assert(rm(x, v).drop_last() =~= rm(x.drop_last(), v));
        }
    }
}

proof fn lemma_ecsum_absent(x: Seq<(EV, int)>, u: EV)
    requires forall|q: int| 0 <= q < x.len() ==> (#[trigger] x[q]).0 != u,
    ensures ecsum(x, u) == 0,
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        assert forall|q: int| 0 <= q < y.len() implies (#[trigger] y[q]).0 != u by { assert(y[q] == x[q]); }
        lemma_ecsum_absent(y, u);
        assert(x[x.len() - 1] == x.last());
    }
}

proof fn lemma_zall_glin(n: spec_fn(EV) -> int, x: Seq<(EV, int)>, m: int)
    requires m >= 0, zall(x, m),
    ensures zm(glin(n, x), m),
    decreases x.len(),
{
    if x.len() == 0 {
        lemma_zm0(m);
    } else {
        let v = x.last().0;
        let r = rm(x, v);
        lemma_rm(n, x, v);
        lemma_rm(n, x.drop_last(), v);
        assert forall|u: EV| zm(#[trigger] ecsum(r, u), m) by {
            lemma_ecsum_rm(x, v, u);
            lemma_zm0(m);
            assert(zm(ecsum(x, u), m));
        }
        lemma_zall_glin(n, r, m);
        assert(zm(ecsum(x, v), m));
        if m > 0 { lemma_mod0_mul(ecsum(x, v), n(v), m); }
        lemma_zm_add(ecsum(x, v) * n(v), glin(n, r), m);
    }
}

/// `emod` names only the variables that occur; the others' sums are 0.
pub proof fn lemma_emod_zall(x: Seq<(EV, int)>, m: int)
    requires m >= 0, emod(x, m),
    ensures zall(x, m),
{
    assert forall|u: EV| zm(#[trigger] ecsum(x, u), m) by {
        if exists|q: int| 0 <= q < x.len() && x[q].0 == u {
            let q = choose|q: int| 0 <= q < x.len() && x[q].0 == u;
            assert(x[q].0 == u);
        } else {
            lemma_ecsum_absent(x, u);
            lemma_zm0(m);
        }
    }
}

pub proof fn lemma_zall_emod(x: Seq<(EV, int)>, m: int)
    requires zall(x, m),
    ensures emod(x, m),
{
    assert forall|q: int| 0 <= q < x.len() implies if m == 0 { ecsum(x, (#[trigger] x[q]).0) == 0 } else { ecsum(x, x[q].0) % m == 0 } by {
        assert(zm(ecsum(x, x[q].0), m));
    }
}

pub proof fn lemma_glin_emod_at(n: spec_fn(EV) -> int, x: Seq<(EV, int)>, m: int)
    requires m >= 0, emod(x, m),
    ensures if m == 0 { glin(n, x) == 0 } else { glin(n, x) % m == 0 },
{
    lemma_emod_zall(x, m);
    lemma_zall_glin(n, x, m);
}

pub proof fn lemma_prem_cat_at(n: spec_fn(EV) -> int, x: Prem, y: Prem)
    requires prem_holds(n, x), prem_holds(n, y),
    ensures prem_holds(n, pcat(x, y)),
{
    let z = pcat(x, y);
    assert forall|j: int| 0 <= j < z.pi.len() implies gholds(n, #[trigger] z.pi[j]) by {
        if j < x.pi.len() { assert(z.pi[j] == x.pi[j]); } else { assert(z.pi[j] == y.pi[j - x.pi.len()]); }
    }
    assert forall|j: int| 0 <= j < z.pe.len() implies gzero(n, #[trigger] z.pe[j]) by {
        if j < x.pe.len() { assert(z.pe[j] == x.pe[j]); } else { assert(z.pe[j] == y.pe[j - x.pe.len()]); }
    }
    assert forall|j: int| 0 <= j < z.pc.len() implies gcong(n, #[trigger] z.pc[j]) by {
        if j < x.pc.len() { assert(z.pc[j] == x.pc[j]); } else { assert(z.pc[j] == y.pc[j - x.pc.len()]); }
    }
}

pub proof fn lemma_glin_cat()
    ensures st_glin_cat(),
{
    assert forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, y: Seq<(EV, int)>| #[trigger] glin(n, x + y) == glin(n, x) + glin(n, y) by {
        lemma_glin_cat_at(n, x, y);
    }
}

pub proof fn lemma_glin_sc()
    ensures st_glin_sc(),
{
    assert forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, l: int| #[trigger] glin(n, sc(x, l)) == l * glin(n, x) by {
        lemma_glin_sc_at(n, x, l);
    }
}

pub proof fn lemma_glin_emod()
    ensures st_glin_emod(),
{
    assert forall|n: spec_fn(EV) -> int, x: Seq<(EV, int)>, m: int| #![trigger emod(x, m), glin(n, x)]
        m >= 0 && emod(x, m) implies if m == 0 { glin(n, x) == 0 } else { glin(n, x) % m == 0 } by {
        lemma_glin_emod_at(n, x, m);
    }
}

pub proof fn lemma_prem_cat()
    ensures st_prem_cat(),
{
    assert forall|n: spec_fn(EV) -> int, x: Prem, y: Prem| prem_holds(n, x) && prem_holds(n, y) implies #[trigger] prem_holds(n, pcat(x, y)) by {
        lemma_prem_cat_at(n, x, y);
    }
}

// ---- L2: Farkas ----

/// A nonnegative combination of inequalities that hold is `<= 0`.
proof fn lemma_cts_le(n: spec_fn(EV) -> int, ps: Seq<LF<EV>>, ls: Seq<(u64, int)>)
    requires
        forall|j: int| 0 <= j < ps.len() ==> gholds(n, #[trigger] ps[j]),
        idx_ok(ls, ps.len()),
        forall|q: int| 0 <= q < ls.len() ==> (#[trigger] ls[q]).1 >= 0,
    ensures glin(n, cts(ps, ls)) + ccs(ps, ls) <= 0,
    decreases ls.len(),
{
    if ls.len() > 0 {
        let y = ls.drop_last();
        assert forall|q: int| 0 <= q < y.len() implies (#[trigger] y[q]).0 < ps.len() && y[q].1 >= 0 by { assert(y[q] == ls[q]); }
        lemma_cts_le(n, ps, y);
        assert(ls[ls.len() - 1] == ls.last());
        let (i, l) = (ls.last().0 as int, ls.last().1);
        assert(gholds(n, ps[i]));
        lemma_glin_cat_at(n, cts(ps, y), sc(ps[i].ts, l));
        lemma_glin_sc_at(n, ps[i].ts, l);
        let (g, c) = (glin(n, ps[i].ts), ps[i].c);
        let s = g + c;
        assert(l * g + l * c == l * s) by (nonlinear_arith) requires s == g + c;
        assert(l * s <= 0) by (nonlinear_arith) requires l >= 0, s <= 0;
    }
}

/// Any combination of equalities that hold is `== 0`.
proof fn lemma_cts_eq(n: spec_fn(EV) -> int, ps: Seq<LF<EV>>, ls: Seq<(u64, int)>)
    requires
        forall|j: int| 0 <= j < ps.len() ==> gzero(n, #[trigger] ps[j]),
        idx_ok(ls, ps.len()),
    ensures glin(n, cts(ps, ls)) + ccs(ps, ls) == 0,
    decreases ls.len(),
{
    if ls.len() > 0 {
        let y = ls.drop_last();
        assert forall|q: int| 0 <= q < y.len() implies (#[trigger] y[q]).0 < ps.len() by { assert(y[q] == ls[q]); }
        lemma_cts_eq(n, ps, y);
        assert(ls[ls.len() - 1] == ls.last());
        let (i, l) = (ls.last().0 as int, ls.last().1);
        assert(gzero(n, ps[i]));
        lemma_glin_cat_at(n, cts(ps, y), sc(ps[i].ts, l));
        lemma_glin_sc_at(n, ps[i].ts, l);
        let (g, c) = (glin(n, ps[i].ts), ps[i].c);
        let s = g + c;
        assert(l * g + l * c == l * s) by (nonlinear_arith) requires s == g + c;
        assert(l * s == 0) by (nonlinear_arith) requires s == 0;
    }
}

/// The witness's combination: `glin(fts) + fc <= 0`.
proof fn lemma_fts(n: spec_fn(EV) -> int, p: Prem, w: FWit)
    requires prem_holds(n, p), fidx(p, w),
    ensures glin(n, fts(p, w)) + fc(p, w) <= 0,
{
    let (li, le) = (li_of(w), le_of(w));
    assert forall|q: int| 0 <= q < li.len() implies (#[trigger] li[q]).1 >= 0 by { assert(li[q].1 == w.li@[q].1 as int); }
    lemma_cts_le(n, p.pi, li);
    lemma_cts_eq(n, p.pe, le);
    lemma_glin_cat_at(n, cts(p.pi, li), cts(p.pe, le));
}

pub proof fn lemma_farkas_at(n: spec_fn(EV) -> int, p: Prem, w: FWit, g: LF<EV>)
    requires prem_holds(n, p), farkas_ok(p, w, g),
    ensures gholds(n, g),
{
    let mu = w.mu as int;
    lemma_fts(n, p, w);
    lemma_glin_emod_at(n, fts(p, w) + sc(g.ts, -mu), 0);
    lemma_glin_cat_at(n, fts(p, w), sc(g.ts, -mu));
    lemma_glin_sc_at(n, g.ts, -mu);
    let x = glin(n, g.ts);
    assert((-mu) * x == -(mu * x)) by (nonlinear_arith);
    // `μ·x + C <= 0` and `μ·g.c <= C + μ - 1`: `μ·(x + g.c) <= μ - 1`, so `x + g.c <= 0`.
    assert(x + g.c <= 0) by (nonlinear_arith) requires mu * x + mu * g.c <= mu - 1, mu >= 1;
}

pub proof fn lemma_farkas_dead_at(n: spec_fn(EV) -> int, p: Prem, w: FWit)
    requires prem_holds(n, p), farkas_dead(p, w),
    ensures false,
{
    lemma_fts(n, p, w);
    lemma_glin_emod_at(n, fts(p, w), 0);
}

pub proof fn lemma_farkas()
    ensures st_farkas(),
{
    assert forall|n: spec_fn(EV) -> int, p: Prem, w: FWit, g: LF<EV>| #![trigger farkas_ok(p, w, g), gholds(n, g)]
        prem_holds(n, p) && farkas_ok(p, w, g) implies gholds(n, g) by {
        lemma_farkas_at(n, p, w, g);
    }
}

pub proof fn lemma_farkas_dead()
    ensures st_farkas_dead(),
{
    assert forall|n: spec_fn(EV) -> int, p: Prem, w: FWit| #![trigger farkas_dead(p, w), prem_holds(n, p)]
        !(prem_holds(n, p) && farkas_dead(p, w)) by {
        if prem_holds(n, p) && farkas_dead(p, w) { lemma_farkas_dead_at(n, p, w); }
    }
}

// ---- L3: congruences, j2 ----

/// An integer combination of congruences of modulus `>= 2^t` that hold is one mod `2^t`.
proof fn lemma_kts(n: spec_fn(EV) -> int, ps: Seq<LC<EV>>, ls: Seq<(u64, int)>, t: nat)
    requires
        forall|j: int| 0 <= j < ps.len() ==> gcong(n, #[trigger] ps[j]),
        idx_ok(ls, ps.len()),
        forall|q: int| 0 <= q < ls.len() ==> t <= ps[(#[trigger] ls[q]).0 as int].t,
    ensures (glin(n, kts(ps, ls)) - krs(ps, ls)) % (pow2(t) as int) == 0,
    decreases ls.len(),
{
    let m = pow2(t) as int;
    lemma_pow2_pos(t);
    if ls.len() == 0 {
        lemma_mod_multiples_basic(0, m);
    } else {
        let y = ls.drop_last();
        assert forall|q: int| 0 <= q < y.len() implies (#[trigger] y[q]).0 < ps.len() && t <= ps[y[q].0 as int].t by {
            assert(y[q] == ls[q]);
        }
        lemma_kts(n, ps, y, t);
        assert(ls[ls.len() - 1] == ls.last());
        let (i, l) = (ls.last().0 as int, ls.last().1);
        let c = ps[i];
        assert(gcong(n, c));
        lemma_glin_cat_at(n, kts(ps, y), sc(c.ts, l));
        lemma_glin_sc_at(n, c.ts, l);
        let s = glin(n, c.ts) - c.r;
        lemma_pow2_adds(t, (c.t - t) as nat);
        lemma_pow2_pos((c.t - t) as nat);
        lemma_mod0_div(s, m, pow2((c.t - t) as nat) as int);
        lemma_mod0_mul(s, l, m);
        let (g, r) = (glin(n, c.ts), c.r);
        assert(l * g - l * r == s * l) by (nonlinear_arith) requires s == g - r;
        lemma_mod0_add(glin(n, kts(ps, y)) - krs(ps, y), s * l, m);
    }
}

pub proof fn lemma_cwit_at(n: spec_fn(EV) -> int, p: Prem, w: CWit, c: LC<EV>)
    requires prem_holds(n, p), cwit_ok(p, w, c),
    ensures gcong(n, c),
{
    let m = pow2(c.t) as int;
    lemma_pow2_pos(c.t);
    let (kc, ke) = (kc_of(w), ke_of(w));
    assert forall|q: int| 0 <= q < kc.len() implies c.t <= p.pc[(#[trigger] kc[q]).0 as int].t by {
        assert(kc[q].0 == w.kc@[q].0);
    }
    lemma_kts(n, p.pc, kc, c.t);
    lemma_cts_eq(n, p.pe, ke);
    let (k, e, s) = (kts(p.pc, kc), cts(p.pe, ke), sc(c.ts, -1));
    lemma_glin_emod_at(n, k + e + s, m);
    lemma_glin_cat_at(n, k + e, s);
    lemma_glin_cat_at(n, k, e);
    lemma_glin_sc_at(n, c.ts, -1);
    // `G - r = (K - R) - (K + E - G) + (R - C - r)` once `E + C == 0`.
    let (gk, ge, gc) = (glin(n, k), glin(n, e), glin(n, c.ts));
    let (rk, ce) = (krs(p.pc, kc), ccs(p.pe, ke));
    lemma_mod0_add(gk - rk, gk + ge - gc, m);
    lemma_mod0_add((gk - rk) - (gk + ge - gc), rk - ce - c.r, m);
}

/// A multiple of `m` strictly inside `(-m, m)` is 0.
proof fn lemma_mod0_small(x: int, m: int)
    requires m > 0, x % m == 0, -m < x < m,
    ensures x == 0,
{
    if x >= 0 {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, m as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x, m);
        vstd::arithmetic::div_mod::lemma_small_mod((x + m) as nat, m as nat);
    }
}

/// WRAP-NE: `d != 0`, `d ≡ E (mod m)`, `|d| < m` and `-m < E <= 0` give `E + 1 <= 0`.
#[verifier::spinoff_prover]
proof fn lemma_wr_at(n: spec_fn(EV) -> int, p: Prem, d: LF<EV>, x: J2, r: Wr)
    requires prem_holds(n, p), glin(n, d.ts) + d.c != 0, x.t <= 64, wr_ok(p, d, x, r),
    ensures glin(n, etsv(r.e@)) + r.ec + 1 <= 0,
{
    reveal(wr_ok);
    let (e, m) = (etsv(r.e@), pow2(x.t as nat) as int);
    lemma_pow2_pos(x.t as nat);
    lemma_farkas_at(n, p, x.le, LF { ts: e, c: r.ec as int });
    lemma_farkas_at(n, p, r.lo, LF { ts: sc(e, -1), c: 1 - m - r.ec });
    lemma_farkas_at(n, p, r.dh, LF { ts: d.ts, c: d.c + 1 - m });
    lemma_farkas_at(n, p, r.dl, LF { ts: sc(d.ts, -1), c: 1 - m - d.c });
    lemma_cwit_at(n, p, x.cg, LC { ts: d.ts + sc(e, -1), t: x.t as nat, r: r.ec - d.c });
    lemma_glin_sc_at(n, e, -1);
    lemma_glin_sc_at(n, d.ts, -1);
    lemma_glin_cat_at(n, d.ts, sc(e, -1));
    let (dv, ev) = (glin(n, d.ts) + d.c, glin(n, e) + r.ec);
    assert((dv - ev) % m == 0);
    if ev == 0 { lemma_mod0_small(dv, m); }
}

pub proof fn lemma_j2_at(n: spec_fn(EV) -> int, p: Prem, d: Option<LF<EV>>, w: Option<J2>)
    requires prem_holds(n, p), ne_ok(n, d),
    ensures prem_holds(n, j2_prem(p, d, w)),
{
    if let (Some(d), Some(x)) = (d, w) {
        let q = j2_prem(p, Some(d), Some(x));
        match x.wr {
            None => {
                let s: int = if x.swap { -1 } else { 1 };
                let g = LF { ts: sc(d.ts, s), c: if x.swap { -d.c } else { d.c } };
                let c = LC { ts: d.ts, t: x.t as nat, r: -d.c };
                if x.t <= 64 && farkas_ok(p, x.le, g) && cwit_ok(p, x.cg, c) {
                    let m = pow2(x.t as nat) as int;
                    lemma_pow2_pos(x.t as nat);
                    lemma_farkas_at(n, p, x.le, g);
                    lemma_cwit_at(n, p, x.cg, c);
                    lemma_glin_sc_at(n, d.ts, s);
                    let dv = glin(n, d.ts) + d.c;
                    assert(dv % m == 0);
                    let y = s * dv;
                    if x.swap { assert(glin(n, g.ts) + g.c == y); } else { assert(glin(n, g.ts) + g.c == y); }
                    if x.swap { lemma_mod0_mul(dv, -1, m); }
                    lemma_neg_mult(y, m);
                }
            },
            Some(r) => if x.t <= 64 && wr_ok(p, d, x, r) { lemma_wr_at(n, p, d, x, r); },
        }
        assert forall|j: int| 0 <= j < q.pi.len() implies gholds(n, #[trigger] q.pi[j]) by {
            if j < p.pi.len() { assert(q.pi[j] == p.pi[j]); }
        }
    }
}

pub proof fn lemma_cwit()
    ensures st_cwit(),
{
    assert forall|n: spec_fn(EV) -> int, p: Prem, w: CWit, c: LC<EV>| #![trigger cwit_ok(p, w, c), gcong(n, c)]
        prem_holds(n, p) && cwit_ok(p, w, c) implies gcong(n, c) by {
        lemma_cwit_at(n, p, w, c);
    }
}

pub proof fn lemma_j2()
    ensures st_j2(),
{
    assert forall|n: spec_fn(EV) -> int, p: Prem, d: Option<LF<EV>>, w: Option<J2>|
        prem_holds(n, p) && ne_ok(n, d) implies #[trigger] prem_holds(n, j2_prem(p, d, w)) by {
        lemma_j2_at(n, p, d, w);
    }
}

/// G1's part of `st_gdom` (L1 to L3), for the composition's `lemma_st_gdom` (G4).
pub proof fn lemma_g1()
    ensures
        st_glin_cat() && st_glin_sc() && st_glin_emod() && st_prem_cat(),
        st_farkas() && st_farkas_dead() && st_cwit() && st_j2(),
{
    lemma_glin_cat();
    lemma_glin_sc();
    lemma_glin_emod();
    lemma_prem_cat();
    lemma_farkas();
    lemma_farkas_dead();
    lemma_cwit();
    lemma_j2();
}

// ---- J (COORD-CT57): a window snapped by a congruence ----

/// `x ≡ r (mod m)` in `[lo, hi]`, with `lo2`, `hi2` the ends moved in to values `≡ r` less than `m` away, lies in
/// `[lo2, hi2]`.
proof fn lemma_snap_ends(x: int, r: int, m: int, lo: int, hi: int, lo2: int, hi2: int)
    requires m > 0, (x - r) % m == 0, lo <= x <= hi, (hi2 - r) % m == 0, hi < hi2 + m, (lo2 - r) % m == 0, lo2 < lo + m,
    ensures lo2 <= x <= hi2,
{
    lemma_mod0_add(x - r, hi2 - r, m);
    lemma_mod0_add(x - r, lo2 - r, m);
    assert((x - r) - (hi2 - r) == x - hi2);
    assert((x - r) - (lo2 - r) == x - lo2);
    if x > hi2 {
        lemma_mod0_mul(x - hi2, -1, m);
        assert((x - hi2) * -1 == hi2 - x);
        lemma_neg_mult(hi2 - x, m);
    }
    if x < lo2 { lemma_neg_mult(x - lo2, m); }
}

/// J's three premises hold where `p` does.
proof fn lemma_snap_at(n: spec_fn(EV) -> int, p: Prem, j: Snap)
    requires prem_holds(n, p),
    ensures gholds(n, snap_hi(p, j)), gholds(n, snap_lo(p, j)), gzero(n, snap_eq(p, j)),
{
    let ts = etsv(j.ts@);
    assert(glin(n, ftriv().ts) == 0);
    if snap_ok(p, j) {
        let m = pow2(j.t as nat) as int;
        lemma_pow2_pos(j.t as nat);
        lemma_farkas_at(n, p, j.fh, LF { ts, c: -(j.hi as int) });
        lemma_farkas_at(n, p, j.fl, LF { ts: sc(ts, -1), c: j.lo as int });
        lemma_cwit_at(n, p, j.cw, LC { ts, t: j.t as nat, r: j.r as int });
        lemma_glin_sc_at(n, ts, -1);
        lemma_snap_ends(glin(n, ts), j.r as int, m, j.lo as int, j.hi as int, j.lo2 as int, j.hi2 as int);
    }
}

/// J (COORD-CT57): `jprem(p, js)` holds where `p` does.
pub proof fn lemma_jprem_at(n: spec_fn(EV) -> int, p: Prem, js: Seq<Snap>)
    requires prem_holds(n, p),
    ensures prem_holds(n, jprem(p, js)),
    decreases js.len(),
{
    if js.len() > 0 {
        lemma_jprem_at(n, p, js.drop_last());
        let q = jprem(p, js.drop_last());
        let j = js.last();
        lemma_snap_at(n, q, j);
        let r = jadd(q, j);
        assert forall|k: int| 0 <= k < r.pi.len() implies gholds(n, #[trigger] r.pi[k]) by {
            if k < q.pi.len() { assert(r.pi[k] == q.pi[k]); assert(gholds(n, q.pi[k])); }
            else if k == q.pi.len() { assert(r.pi[k] == snap_hi(q, j)); }
            else { assert(r.pi[k] == snap_lo(q, j)); }
        }
        assert forall|k: int| 0 <= k < r.pe.len() implies gzero(n, #[trigger] r.pe[k]) by {
            if k < q.pe.len() { assert(r.pe[k] == q.pe[k]); assert(gzero(n, q.pe[k])); } else { assert(r.pe[k] == snap_eq(q, j)); }
        }
        assert forall|k: int| 0 <= k < r.pc.len() implies gcong(n, #[trigger] r.pc[k]) by { assert(gcong(n, q.pc[k])); }
    }
}

// ---- the accumulator (gdom_check_x) ----

pub proof fn lemma_ecsum_cat(x: Seq<(EV, int)>, y: Seq<(EV, int)>, u: EV)
    ensures ecsum(x + y, u) == ecsum(x, u) + ecsum(y, u),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        lemma_ecsum_cat(x, y.drop_last(), u);
    }
}

/// `ecsum` of `x` with entry `j`'s coefficient raised by `a`.
pub proof fn lemma_ecsum_upd(x: Seq<(EV, int)>, j: int, a: int, u: EV)
    requires 0 <= j < x.len(),
    ensures ecsum(x.update(j, (x[j].0, x[j].1 + a)), u) == ecsum(x, u) + if x[j].0 == u { a } else { 0 },
    decreases x.len(),
{
    let z = x.update(j, (x[j].0, x[j].1 + a));
    if j == x.len() - 1 {
        assert(z.drop_last() =~= x.drop_last());
    } else {
        assert(z.drop_last() =~= x.drop_last().update(j, (x[j].0, x[j].1 + a)));
        lemma_ecsum_upd(x.drop_last(), j, a, u);
    }
}

/// `ecsum` of a prefix one longer.
pub proof fn lemma_ecsum_take(x: Seq<(EV, int)>, j: int, u: EV)
    requires 0 <= j < x.len(),
    ensures ecsum(x.take(j + 1), u) == ecsum(x.take(j), u) + if x[j].0 == u { x[j].1 } else { 0 },
{
    assert(x.take(j + 1).drop_last() =~= x.take(j));
}

} // verus!
